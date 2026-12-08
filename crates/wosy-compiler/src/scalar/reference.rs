#[cfg(test)]
use super::control::NamespaceTarget;
use super::control::{
    module_initialization_region, BindingAllocationLengthSlot, BindingInitialization,
    BindingOutput, BindingOutputs, BindingReceiverSlot, BindingRegion, BlockItem, BlockItemKind,
    BlockPosition, BlockRegion, CheckedCallSignature, CheckedOccurrenceTypes,
    ConditionalOutputProjection, ConditionalRegion, FinalOutputSlot, FoldedOccurrence,
    InitializationDestination, InitializationIdentities, InitializationLocal, InitializationMember,
    InitializationName, InitializationStorage, ModuleInitializationCallTarget,
    ModuleInitializationDetail, ModuleInitializationRegion, ModuleInitializationStepKind,
    ModuleInitializationTopology, ShortCircuitRegion, SyntheticOccurrence,
};
use super::control::{
    AssignmentEvaluation, AssignmentGroup, AssignmentProjection, AssignmentReplacement,
    AssignmentSlot, BindingDefinition, CallablePointFacts, FrozenInstall, ScalarDescriptorCandidates, ScalarDescriptorInstall,
};
use super::inference::{CheckedAccessKind, CheckedMember};
use super::*;

pub(crate) mod aggregate;
pub(super) mod self_tail;
#[cfg(any(test, feature = "internal-checker"))]
pub(super) mod pointer_entry;
#[cfg(any(test, feature = "internal-checker"))]
pub(super) mod pointer_call;

#[cfg(test)]
mod input_tests;

#[cfg(test)]
pub(super) mod call_site_comparisons {
    use std::cell::Cell;

    thread_local! {
        static ACTIVE: Cell<Option<usize>> = const { Cell::new(None) };
    }

    pub(in crate::scalar) struct Scope(Option<usize>);

    impl Scope {
        pub(in crate::scalar) fn new() -> Self {
            Self(ACTIVE.replace(Some(0)))
        }

        pub(in crate::scalar) fn count(&self) -> usize {
            ACTIVE.get().expect("active call-site comparisons")
        }
    }

    impl Drop for Scope {
        fn drop(&mut self) {
            ACTIVE.set(self.0);
        }
    }

    pub(super) fn record() {
        if let Some(count) = ACTIVE.get() {
            ACTIVE.set(Some(count + 1));
        }
    }
}

#[cfg(test)]
pub(in crate::scalar) mod stage_observations {
    use super::*;

    #[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
    pub(in crate::scalar) struct Counts {
        pub call_sites: usize,
        pub reference_origins: usize,
        pub output_contracts: usize,
        pub copy_specialization: usize,
    }

    thread_local! {
        static ACTIVE: RefCell<Option<Counts>> = const { RefCell::new(None) };
    }

    pub(in crate::scalar) struct Scope {
        previous: Option<Counts>,
    }

    impl Scope {
        pub(in crate::scalar) fn new() -> Self {
            Self {
                previous: ACTIVE.with(|active| active.replace(Some(Counts::default()))),
            }
        }

        pub(in crate::scalar) fn counts(&self) -> Counts {
            ACTIVE.with(|active| {
                *active
                    .borrow()
                    .as_ref()
                    .expect("active reference-stage observations")
            })
        }
    }

    impl Drop for Scope {
        fn drop(&mut self) {
            ACTIVE.with(|active| active.replace(self.previous.take()));
        }
    }

    fn record(operation: impl FnOnce(&mut Counts)) {
        ACTIVE.with(|active| {
            if let Some(counts) = active.borrow_mut().as_mut() {
                operation(counts);
            }
        });
    }

    pub(super) fn record_call_sites() {
        record(|counts| counts.call_sites += 1);
    }
    pub(super) fn record_reference_origins() {
        record(|counts| counts.reference_origins += 1);
    }
    pub(super) fn record_output_contracts() {
        record(|counts| counts.output_contracts += 1);
    }
    pub(super) fn record_copy_specialization() {
        record(|counts| counts.copy_specialization += 1);
    }
}

#[cfg(test)]
pub(super) fn record_program_reference_origins(
    program: &mut ScalarProgram,
    call_sites: &ModuleCallSites,
) -> Vec<ReferenceAnalysisError> {
    analyze_program_references(program, call_sites).install(program)
}

pub(super) struct ProgramReferenceResults {
    updates: Vec<(usize, FunctionReferenceResult)>,
    errors: Vec<ReferenceAnalysisError>,
}

impl ProgramReferenceResults {
    pub(super) fn install_retaining_aggregate(self, program: &mut ScalarProgram) -> (Vec<ReferenceAnalysisError>, aggregate::InstalledAggregateFacts) {
        let mut facts = aggregate::InstalledAggregateFacts::default();
        for (ordinal, result) in self.updates {
            let ScalarItem::Function(function) = &mut program.items[ordinal] else {
                unreachable!("function result ordinal");
            };
            result.install_body(function, ordinal, None, Some(&mut facts));
        }
        (self.errors, facts)
    }

    pub(super) fn install(self, program: &mut ScalarProgram) -> Vec<ReferenceAnalysisError> {
        install_module_reference_results(&mut program.items, self.updates);
        self.errors
    }
}

pub(super) fn analyze_program_references(
    program: &ScalarProgram,
    call_sites: &ModuleCallSites,
) -> ProgramReferenceResults {
    let (mut updates, mut errors) = derive_and_converge_program_references(program, call_sites);
    if errors.is_empty() {
        errors.extend(specialize_reference_results(
            &mut [ModuleReferenceView {
                source: &program.source,
                items: &program.items,
                results: &mut updates,
            }],
            &program.structs,
            &program.enums,
        ));
    }
    ProgramReferenceResults { updates, errors }
}

fn derive_and_converge_program_references(
    program: &ScalarProgram,
    call_sites: &ModuleCallSites,
) -> (
    Vec<(usize, FunctionReferenceResult)>,
    Vec<ReferenceAnalysisError>,
) {
    let (mut updates, mut errors) = derive_module_reference_origins(
        &program.source,
        &program.items,
        call_sites,
        &program.structs,
        &program.enums,
        false,
    );
    if errors.is_empty() {
        errors.extend(resolve_reference_output_contracts(&mut [
            ModuleReferenceView {
                source: &program.source,
                items: &program.items,
                results: &mut updates,
            },
        ]));
    }
    (updates, errors)
}

#[derive(Eq, Ord, PartialEq, PartialOrd)]
enum ReferenceOriginKey {
    Fresh((u32, u32), (u32, u32)),
    BorrowedFrom(usize, (u32, u32)),
    Null((u32, u32)),
    Invalid((u32, u32), (u32, u32)),
}

impl ReferenceOriginKey {
    fn of(fact: &ReferenceOrigin) -> Self {
        let range = |span: ByteSpan| (span.start, span.end);
        match fact {
            ReferenceOrigin::Fresh { allocation, loan } => {
                Self::Fresh(range(loan.creation_span), range(allocation.creation_span))
            }
            ReferenceOrigin::BorrowedFrom { parameter, loan } => {
                Self::BorrowedFrom(*parameter, range(loan.creation_span))
            }
            ReferenceOrigin::Null { span } => Self::Null(range(*span)),
            ReferenceOrigin::Invalid { origin_span, conflict_span } => {
                Self::Invalid(range(*origin_span), range(*conflict_span))
            }
        }
    }
}

enum ReferenceOriginBucket {
    Single(ReferenceOriginId),
    Shared(Vec<ReferenceOriginId>),
}

#[derive(Default)]
struct ReferenceOriginIndex {
    by_key: BTreeMap<ReferenceOriginKey, ReferenceOriginBucket>,
}

impl ReferenceOriginIndex {
    fn intern(
        &mut self,
        facts: &mut Vec<ReferenceOrigin>,
        origin: ReferenceOrigin,
    ) -> ReferenceOriginId {
        use std::collections::btree_map::Entry;

        let id = ReferenceOriginId(facts.len());
        match self.by_key.entry(ReferenceOriginKey::of(&origin)) {
            Entry::Occupied(mut entry) => {
                let bucket = entry.get_mut();
                match bucket {
                    ReferenceOriginBucket::Single(first) => {
                        if facts[first.0] == origin {
                            return *first;
                        }
                        *bucket = ReferenceOriginBucket::Shared(vec![*first, id]);
                    }
                    ReferenceOriginBucket::Shared(ids) => {
                        if let Some(previous) = ids.iter().copied().find(|id| facts[id.0] == origin) {
                            return previous;
                        }
                        ids.push(id);
                    }
                }
            }
            Entry::Vacant(entry) => {
                entry.insert(ReferenceOriginBucket::Single(id));
            }
        }
        facts.push(origin);
        id
    }
}

pub(super) struct ReferenceFlowBuilder<'a> {
    capture_call_points: bool,
    aggregate_facts: aggregate::AggregateFlowFacts,
    aggregate_result: aggregate::AggregateFlowResult,
    returning_leaf_prefix: bool,
    formal_forward_shape: Option<(Option<CfgPointId>, Option<CfgPointId>)>,
    independent_checked_query: bool,
    checked_scalar_storage: BTreeSet<ReferenceBindingId>,
    checked_result_origins: BTreeSet<ReferenceOriginId>,
    proof_points: CallablePointFacts,
    pub(super) source: SourceIdentity,
    pub(super) function_span: ByteSpan,
    pub(super) names: BTreeMap<String, ReferenceBindingId>,
    pub(super) module_names: &'a HashSet<String>,
    pub(super) call_sites: &'a FunctionCallSites,
    pub(super) origins: HashMap<ReferenceBindingId, BTreeSet<ReferenceOriginId>>,
    pub(super) checked: HashSet<ReferenceBindingId>,
    pub(super) binding_types: HashMap<ReferenceBindingId, ScalarType>,
    pub(super) structs: &'a [ScalarStruct],
    pub(super) enums: &'a [ScalarEnum],
    pub(super) generic_parameters: BTreeSet<String>,
    pub(super) dereference_points: HashMap<OccurrenceOrdinal, CfgPointId>,
    origin_index: ReferenceOriginIndex,
    pub(super) cfg: ScalarReferenceCfg,
    pub(super) next_scope: usize,
    pub(super) cursor: Option<CfgPointId>,
}

#[derive(Debug)]
pub(super) enum ReferenceValue {
    Other,
    Checked(BTreeSet<ReferenceOriginId>),
    Uncomputed,
}

#[derive(Default)]
struct ReferenceBlockResult {
    scalar: Option<ReferenceValue>,
    output_points: Vec<CfgPointId>,
}

struct ReferenceConditionalArm {
    end: CfgPointId,
    result: ReferenceBlockResult,
}

enum ReferenceAssignmentDestination<'a> {
    RawName,
    PreparedName(&'a DirectDestinationIdentity),
    EvaluationOnly,
    Through(CfgPointId),
    Resolved(ReferencePlaceId),
}

#[derive(Clone, Copy)]
enum CheckedReadSource<'a> {
    Place(OccurrenceOrdinal),
    SyntheticMember,
    PreparedMember {
        binding: &'a ReferenceBindingId,
        ty: &'a ScalarType,
    },
}

struct ReferencePlaceRoot<'a> {
    place: &'a ScalarPlace,
    ordinal: OccurrenceOrdinal,
}

enum PreparedPlaceRoot<'a> {
    Lexical(&'a ReferenceBindingId),
    NonLexical,
}

impl<'a> ReferenceFlowBuilder<'a> {
    pub(super) fn new(
        source: &SourceIdentity,
        function: &ScalarFunction,
        module_names: &'a HashSet<String>,
        call_sites: &'a FunctionCallSites,
        structs: &'a [ScalarStruct],
        enums: &'a [ScalarEnum],
    ) -> Self {
        Self {
            capture_call_points: false,
            aggregate_facts: aggregate::AggregateFlowFacts::default(),
            aggregate_result: aggregate::AggregateFlowResult::default(),
            returning_leaf_prefix: true,
            formal_forward_shape: None,
            independent_checked_query: aggregate::checked_scalar_output(&call_sites.boundary.root_outputs),
            checked_scalar_storage: BTreeSet::new(),
            checked_result_origins: BTreeSet::new(),
            proof_points: CallablePointFacts::default(),
            source: source.clone(),
            function_span: function.span,
            names: BTreeMap::new(),
            module_names,
            call_sites,
            origins: HashMap::new(),
            checked: HashSet::new(),
            #[cfg(any(test, feature = "internal-checker"))]
            binding_types: call_sites.contextual_formal.iter()
                .map(|(binding, ty, _)| (binding.clone(), ty.clone())).collect(),
            #[cfg(not(any(test, feature = "internal-checker")))]
            binding_types: HashMap::new(),
            structs,
            enums,
            generic_parameters: call_sites
                .boundary
                .generics
                .iter()
                .map(|parameter| parameter.name.clone())
                .collect(),
            dereference_points: HashMap::new(),
            origin_index: ReferenceOriginIndex::default(),
            cfg: ScalarReferenceCfg {
                primary_call_points: HashMap::new(),
                facts: Vec::new(),
                points: Vec::new(),
                initial_points: Vec::new(),
                allocations: BTreeSet::new(),
                specialized_policies: Vec::new(),
            },
            next_scope: 0,
            cursor: None,
        }
    }

    fn assignment_output_types(
        &self,
        group: &AssignmentGroup,
    ) -> Result<Vec<ScalarType>, ReferenceAnalysisError> {
        group
            .destinations()
            .map(|slot| match &slot.replacement {
                AssignmentReplacement::Resolved(ty) => Ok(ty.clone()),
                AssignmentReplacement::Missing => Err(self.missing_context(
                    slot.target_span,
                    ReferenceAnalysisErrorReason::MissingResolvedBinding,
                )),
                AssignmentReplacement::StructuralOnly => {
                    unreachable!("reference assignments are owned by a callable")
                }
            })
            .collect()
    }

    fn call_target(
        &self,
        expression: &ScalarExpression,
        ordinal: OccurrenceOrdinal,
    ) -> Result<ResolvedCallTarget, ReferenceAnalysisError> {
        let span = expression_span(expression);
        self.call_sites
            .resolved_call_site(ordinal)
            .map(|site| site.target.clone())
            .ok_or_else(|| {
                self.missing_context(
                    span,
                    ReferenceAnalysisErrorReason::MissingResolvedCallTarget,
                )
            })
    }

    fn structural_child(&self, parent: OccurrenceParent, edge: OccurrenceEdge) -> OccurrenceNode {
        *self
            .call_sites
            .structure
            .edges
            .get(&(parent, edge))
            .unwrap_or_else(|| {
                panic!(
                    "missing structural child {parent:?}/{edge:?} in {:?} callable {:?}",
                    self.source, self.function_span
                )
            })
    }

    fn expression_ordinal(
        &self,
        parent: OccurrenceParent,
        edge: OccurrenceEdge,
    ) -> OccurrenceOrdinal {
        let OccurrenceNode::Expression(ordinal) = self.structural_child(parent, edge) else {
            panic!(
                "expected expression child {parent:?}/{edge:?} in {:?}",
                self.source
            )
        };
        ordinal
    }

    fn place_ordinal(&self, parent: OccurrenceParent, edge: OccurrenceEdge) -> OccurrenceOrdinal {
        let OccurrenceNode::Place(ordinal) = self.structural_child(parent, edge) else {
            panic!(
                "expected place child {parent:?}/{edge:?} in {:?}",
                self.source
            )
        };
        ordinal
    }

    fn block_ordinal(&self, parent: OccurrenceParent, edge: OccurrenceEdge) -> BlockOrdinal {
        let OccurrenceNode::Block(ordinal) = self.structural_child(parent, edge) else {
            panic!(
                "expected block child {parent:?}/{edge:?} in {:?}",
                self.source
            )
        };
        ordinal
    }

    fn expression_child(
        &mut self,
        expression: &ScalarExpression,
        scope: ReferenceScopeId,
        parent: OccurrenceParent,
        edge: OccurrenceEdge,
    ) -> Result<ReferenceValue, ReferenceAnalysisError> {
        let ordinal = self.expression_ordinal(parent, edge);
        self.expression(expression, scope, ordinal)
    }

    fn place_root<'p>(
        &self,
        mut place: &'p ScalarPlace,
        mut ordinal: OccurrenceOrdinal,
    ) -> ReferencePlaceRoot<'p> {
        while let ScalarPlace::Field { base, .. } | ScalarPlace::Index { base, .. } = place {
            ordinal =
                self.place_ordinal(OccurrenceParent::Place(ordinal), OccurrenceEdge::PlaceBase);
            place = base;
        }
        ReferencePlaceRoot { place, ordinal }
    }

    fn intern(&mut self, origin: ReferenceOrigin) -> ReferenceOriginId {
        self.origin_index.intern(&mut self.cfg.facts, origin)
    }

    fn point(
        &mut self,
        kind: CfgPointKind,
        span: ByteSpan,
        scope: ReferenceScopeId,
        possible_origins: BTreeSet<ReferenceOriginId>,
    ) -> CfgPointId {
        self.point_with_origins(kind, span, scope, Some(possible_origins))
    }

    fn point_with_origins(
        &mut self,
        kind: CfgPointKind,
        span: ByteSpan,
        scope: ReferenceScopeId,
        possible_origins: Option<BTreeSet<ReferenceOriginId>>,
    ) -> CfgPointId {
        self.returning_leaf_prefix = self.returning_leaf_prefix && aggregate::returning_leaf_point(&kind);
        let id = CfgPointId(self.cfg.points.len());
        self.formal_forward_shape = self.formal_forward_shape.and_then(|(moved, call)| {
            match &kind {
                CfgPointKind::Move { place, .. }
                    if moved.is_none() && call.is_none() && place.projections.is_empty() =>
                    Some((Some(id), None)),
                CfgPointKind::Call { output: 0, target: ResolvedCallTarget::ModuleCallable { .. },
                    argument_points, .. }
                    if moved.is_some() && call.is_none() && argument_points.len() == 1 =>
                    Some((moved, Some(id))),
                CfgPointKind::ReturnOutput { output: 0, value_point, checked: true }
                    if self.independent_checked_query && call == Some(*value_point) =>
                    Some((moved, call)),
                _ if aggregate::returning_leaf_point(&kind) => Some((moved, call)),
                _ => None,
            }
        });
        if let Some(previous) = self.cursor {
            self.cfg.points[previous.0].successors.push(id);
        }
        self.cfg.points.push(ReferenceFlowPoint {
            id,
            kind,
            source_span: SourceSpan::new(self.source.clone(), span),
            scope,
            possible_origins,
            successors: Vec::new(),
        });
        self.cursor = Some(id);
        id
    }

    fn uncomputed_point(&mut self, kind: CfgPointKind, span: ByteSpan, scope: ReferenceScopeId) {
        self.point_with_origins(kind, span, scope, None);
    }

    fn missing_origin(
        &self,
        span: ByteSpan,
        binding_id: ReferenceBindingId,
        reason: ReferenceAnalysisErrorReason,
    ) -> ReferenceAnalysisError {
        ReferenceAnalysisError::MissingOrigin {
            source_span: SourceSpan::new(self.source.clone(), span),
            binding_id,
            reason,
        }
    }

    fn missing_context(
        &self,
        span: ByteSpan,
        reason: ReferenceAnalysisErrorReason,
    ) -> ReferenceAnalysisError {
        ReferenceAnalysisError::MissingContext {
            source_span: SourceSpan::new(self.source.clone(), span),
            reason,
        }
    }

    fn binding(
        &self,
        name: &str,
        span: ByteSpan,
    ) -> Result<ReferenceBindingId, ReferenceAnalysisError> {
        self.names
            .get(name)
            .cloned()
            .ok_or_else(|| self.missing_binding(name, span))
    }

    fn missing_binding(&self, name: &str, span: ByteSpan) -> ReferenceAnalysisError {
        ReferenceAnalysisError::MissingBinding {
            source_span: SourceSpan::new(self.source.clone(), span),
            name: name.to_owned(),
        }
    }

    fn named_expression_binding(
        &self,
        name: &str,
        span: ByteSpan,
        ordinal: OccurrenceOrdinal,
    ) -> Result<ReferenceBindingId, ReferenceAnalysisError> {
        match self.prepared_name_identity(ordinal, span)? {
            Some(PlainNameIdentity::Lexical(binding)) => Ok(binding.clone()),
            Some(PlainNameIdentity::ModuleValue(_) | PlainNameIdentity::Null) => {
                Err(self.missing_binding(name, span))
            }
            None => self.binding(name, span),
        }
    }

    fn named_place_binding(
        &self,
        name: &str,
        span: ByteSpan,
        ordinal: OccurrenceOrdinal,
    ) -> Result<ReferenceBindingId, ReferenceAnalysisError> {
        match self.prepared_place_root(ordinal, span)? {
            Some(PreparedPlaceRoot::Lexical(binding)) => Ok(binding.clone()),
            Some(PreparedPlaceRoot::NonLexical) => Err(self.missing_binding(name, span)),
            None => self.binding(name, span),
        }
    }

    fn prepared_name_identity(
        &self,
        ordinal: OccurrenceOrdinal,
        span: ByteSpan,
    ) -> Result<Option<&PlainNameIdentity>, ReferenceAnalysisError> {
        match &self.call_sites.plain_names {
            PlainNameFacts::Raw => Ok(None),
            PlainNameFacts::Prepared(identities) => {
                identities.get(&ordinal).map(Some).ok_or_else(|| {
                    self.missing_context(span, ReferenceAnalysisErrorReason::MissingResolvedBinding)
                })
            }
        }
    }

    fn prepared_member_identity(
        &self,
        ordinal: OccurrenceOrdinal,
        span: ByteSpan,
    ) -> Result<Option<&'a PreparedMemberIdentity>, ReferenceAnalysisError> {
        let MemberFacts::Prepared(members) = &self.call_sites.members else {
            return Ok(None);
        };
        members.get(&ordinal).map(Some).ok_or_else(|| {
            self.missing_context(span, ReferenceAnalysisErrorReason::MissingResolvedBinding)
        })
    }

    fn checked_member_type(
        &self,
        ordinal: OccurrenceOrdinal,
        span: ByteSpan,
    ) -> Result<&'a ScalarType, ReferenceAnalysisError> {
        self.call_sites
            .structure
            .checked_types
            .expressions
            .get(&ordinal)
            .ok_or_else(|| {
                self.missing_context(span, ReferenceAnalysisErrorReason::MissingResolvedBinding)
            })
    }

    fn raw_member_field(
        &self,
        id: &ScalarStructId,
        name: &str,
        span: ByteSpan,
    ) -> Result<&'a ScalarStructField, ReferenceAnalysisError> {
        self.structs
            .iter()
            .find(|structure| structure.id == *id)
            .and_then(|structure| structure.fields.iter().find(|field| field.name == name))
            .ok_or_else(|| {
                self.missing_context(span, ReferenceAnalysisErrorReason::MissingResolvedBinding)
            })
    }

    fn assignment_place(
        &self,
        place: &ScalarPlace,
        target_span: ByteSpan,
    ) -> Result<ReferencePlaceId, ReferenceAnalysisError> {
        let root = reference_root(place);
        let (binding, parent) = match root {
            ScalarPlace::Contextual { binding, .. } => (binding.clone(), None),
            ScalarPlace::Name { name, span } => (self.binding(name, *span)?, None),
            ScalarPlace::Dereference { pointer, .. } => {
                let ScalarExpression::Name { name, span } = pointer.as_ref() else {
                    return Err(self.missing_context(
                        target_span,
                        ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                    ));
                };
                let pointer_binding = self.binding(name, *span)?;
                let origins = self.required(&pointer_binding, *span)?;
                let loans = origins
                    .iter()
                    .map(|origin| match &self.cfg.facts[origin.0] {
                        ReferenceOrigin::Fresh { loan, .. }
                        | ReferenceOrigin::BorrowedFrom { loan, .. } => Ok(loan),
                        ReferenceOrigin::Null { .. } | ReferenceOrigin::Invalid { .. } => Err(self
                            .missing_context(
                                *span,
                                ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                            )),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let [loan] = loans.as_slice() else {
                    return Err(self.missing_context(
                        *span,
                        ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                    ));
                };
                (loan.origin_place.binding.clone(), Some(*loan))
            }
            ScalarPlace::Field { .. } | ScalarPlace::Index { .. } => unreachable!(),
        };
        Ok(self.reference_place(place, binding, parent))
    }

    fn reference_place(
        &self,
        place: &ScalarPlace,
        binding: ReferenceBindingId,
        parent: Option<&ReferenceLoanId>,
    ) -> ReferencePlaceId {
        let mut projections = Vec::new();
        collect_reference_projections(place, parent, &mut projections);
        ReferencePlaceId {
            source: self.source.clone(),
            function_span: self.function_span,
            declaration_span: binding.declaration_span,
            block_span: binding.block_span,
            binding,
            projections,
            place: place.clone(),
        }
    }

    fn required(
        &self,
        id: &ReferenceBindingId,
        span: ByteSpan,
    ) -> Result<BTreeSet<ReferenceOriginId>, ReferenceAnalysisError> {
        self.origins
            .get(id)
            .filter(|set| !set.is_empty())
            .cloned()
            .ok_or_else(|| {
                self.missing_origin(
                    span,
                    id.clone(),
                    ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                )
            })
    }

    fn pointer_cast_origins(
        &mut self,
        raw: &ScalarExpression,
        ordinal: OccurrenceOrdinal,
        mutability: ScalarReferenceMutability,
        span: ByteSpan,
    ) -> Result<BTreeSet<ReferenceOriginId>, ReferenceAnalysisError> {
        let is_null = match raw {
            ScalarExpression::Name { name, span } => {
                match self.prepared_name_identity(ordinal, *span)? {
                    Some(identity) => matches!(identity, PlainNameIdentity::Null),
                    None => name == "null",
                }
            }
            _ => false,
        };
        let fact = if is_null {
            ReferenceOrigin::Null { span }
        } else {
            let binding = match raw {
                ScalarExpression::Name {
                    name,
                    span: raw_span,
                } => Some(self.named_expression_binding(name, *raw_span, ordinal)?),
                ScalarExpression::RawAddress { place, .. } => {
                    let root = self.place_root(
                        place,
                        self.place_ordinal(
                            OccurrenceParent::Expression(ordinal),
                            OccurrenceEdge::ExpressionPlace,
                        ),
                    );
                    match root.place {
                        ScalarPlace::Name { name, span } => {
                            Some(self.named_place_binding(name, *span, root.ordinal)?)
                        }
                        _ => None,
                    }
                }
                _ => None,
            };
            let binding = binding.unwrap_or_else(|| ReferenceBindingId {
                source: self.source.clone(),
                function_span: self.function_span,
                declaration_span: span,
                block_span: self.function_span,
                kind: ReferenceBindingKind::CallOutput {
                    point: CfgPointId(self.cfg.points.len()),
                    output: 0,
                },
            });
            let place = match raw {
                ScalarExpression::Name {
                    name,
                    span: raw_span,
                } => ScalarPlace::Name {
                    name: name.clone(),
                    span: *raw_span,
                },
                ScalarExpression::RawAddress { place, .. } => place.clone(),
                _ => ScalarPlace::Name {
                    name: "core.pointer_cast".to_owned(),
                    span,
                },
            };
            ReferenceOrigin::Fresh {
                allocation: ReturnedAllocationId {
                    source: binding.source.clone(),
                    function_span: binding.function_span,
                    declaration_span: binding.declaration_span,
                    creation_span: span,
                },
                loan: ReferenceLoanId {
                    mode: mutability,
                    origin_place: ReferencePlaceId {
                        source: binding.source.clone(),
                        function_span: binding.function_span,
                        declaration_span: binding.declaration_span,
                        block_span: binding.block_span,
                        binding,
                        projections: Vec::new(),
                        place,
                    },
                    creation_span: span,
                    parent: None,
                },
            }
        };
        Ok(BTreeSet::from([self.intern(fact)]))
    }

    fn conditional_branches(
        &mut self,
        condition: &ScalarExpression,
        then_branch: &ScalarBlock,
        else_branch: Option<&ScalarBlock>,
        scope: ReferenceScopeId,
        region: &ConditionalRegion,
        projected_origins: bool,
    ) -> Result<[ReferenceConditionalArm; 2], ReferenceAnalysisError> {
        let (condition_ordinal, then_block, else_block) = match region {
            ConditionalRegion::Value {
                condition,
                then_block,
                else_block,
                ..
            } => (*condition, *then_block, Some(*else_block)),
            ConditionalRegion::Unit {
                condition,
                then_block,
                ..
            } => (*condition, *then_block, None),
        };
        self.expression(condition, scope, condition_ordinal)?;
        let branch = self.point(
            CfgPointKind::Branch {
                condition: condition.clone(),
            },
            expression_span(condition),
            scope,
            BTreeSet::new(),
        );
        let incoming_names = self.names.clone();
        let incoming_origins = self.origins.clone();
        let incoming_checked = self.checked.clone();
        let then_arm = ReferenceConditionalArm {
            result: self.block_result(then_branch, then_block, projected_origins)?,
            end: self.cursor.expect("then branch terminal"),
        };
        let then_checked = self.checked.clone();

        self.names = incoming_names;
        self.origins = incoming_origins.clone();
        self.checked = incoming_checked.clone();
        self.cursor = Some(branch);
        let else_arm = match (else_branch, else_block) {
            (Some(else_branch), Some(else_block)) => ReferenceConditionalArm {
                result: self.block_result(else_branch, else_block, projected_origins)?,
                end: self.cursor.expect("else branch terminal"),
            },
            (None, None) => ReferenceConditionalArm {
                result: ReferenceBlockResult::default(),
                end: branch,
            },
            _ => unreachable!("conditional syntax and region disagree on else arm"),
        };
        self.checked.extend(then_checked);
        self.origins.clear();
        self.cursor = None;
        Ok([then_arm, else_arm])
    }

    fn conditional(
        &mut self,
        condition: &ScalarExpression,
        then_branch: &ScalarBlock,
        else_branch: Option<&ScalarBlock>,
        span: ByteSpan,
        scope: ReferenceScopeId,
        region: &ConditionalRegion,
        projected_origins: bool,
    ) -> Result<ReferenceValue, ReferenceAnalysisError> {
        let [then_arm, else_arm] = self.conditional_branches(
            condition,
            then_branch,
            else_branch,
            scope,
            region,
            projected_origins,
        )?;
        let joined_value = then_arm.result.scalar.is_some() && else_arm.result.scalar.is_some();
        let join = match (
            projected_origins,
            then_arm.result.output_points.as_slice(),
            else_arm.result.output_points.as_slice(),
        ) {
            (true, [then_point], [else_point]) => self.point_with_origins(
                CfgPointKind::ConditionalOutput {
                    then_point: *then_point,
                    else_point: *else_point,
                },
                span,
                scope,
                None,
            ),
            _ if joined_value => self.point_with_origins(CfgPointKind::Join, span, scope, None),
            _ => self.point(CfgPointKind::Join, span, scope, BTreeSet::new()),
        };
        if joined_value && matches!(self.cfg.points[join.0].kind, CfgPointKind::Join) {
            if let ([then_point], [else_point]) = (
                then_arm.result.output_points.as_slice(),
                else_arm.result.output_points.as_slice(),
            ) {
                self.aggregate_facts.receipt_loan_forwarding.insert(join, vec![*then_point, *else_point]);
            }
        }
        self.cfg.points[then_arm.end.0].successors.push(join);
        self.cfg.points[else_arm.end.0].successors.push(join);
        Ok(if joined_value {
            ReferenceValue::Uncomputed
        } else {
            ReferenceValue::Other
        })
    }

    fn projected_conditional(
        &mut self,
        expression: &ScalarExpression,
        scope: ReferenceScopeId,
        block: &BlockRegion,
        primary: &FinalOutputSlot,
        row: &ConditionalOutputProjection,
    ) -> Result<ReferenceBlockResult, ReferenceAnalysisError> {
        let ScalarExpression::If {
            condition,
            then_branch,
            else_branch,
            ..
        } = expression
        else {
            unreachable!("checked output projection requires a value conditional")
        };
        let region = &self.call_sites.conditionals[&primary.expression];
        let [then_arm, else_arm] = self.conditional_branches(
            condition,
            then_branch,
            Some(else_branch),
            scope,
            region,
            true,
        )?;
        let arity = row.types.len();
        assert!(arity > 1);
        if scope == ReferenceScopeId(0)
            && matches!(row.types.first(), Some(ScalarType::CheckedReference { .. }))
            && row.types.iter().skip(1).all(|ty| aggregate::ordinary_value(ty) || matches!(ty, ScalarType::Enum(_)))
        {
            if let ConditionalRegion::Value { then_block, else_block, .. } = region {
                for (arm, ordinal) in [(&then_arm, *then_block), (&else_arm, *else_block)] {
                    if arm.result.output_points.first().is_some_and(|point| {
                        self.aggregate_facts.local_array_nulls.contains(point)
                    }) {
                        self.aggregate_facts.local_array_failure_arms.insert(arm.end, ordinal);
                    }
                    if self.aggregate_facts.local_array_copy_allocation.is_some()
                        && matches!(&self.call_sites.named_place_roots, NamedPlaceRootFacts::Prepared(_))
                        && matches!(row.types.first(), Some(ScalarType::CheckedReference { inner, .. })
                            if matches!(inner.as_ref(), ScalarType::Struct(id) if
                                self.structs.iter().find(|structure| &structure.id == id).is_some_and(|structure| {
                                    let mut pointers = 0;
                                    structure.fields.iter().all(|field| match &field.ty {
                                        ScalarType::RawPointer(_) => { pointers += 1; true }
                                        ty => aggregate::ordinary_value(ty),
                                    }) && pointers == 1
                                })))
                    {
                        let terminal = match arm.result.output_points.first() {
                            Some(point) if self.aggregate_facts.local_array_nulls.contains(point) =>
                                aggregate::CheckedProducerTerminal::Null(*point),
                            Some(point) => {
                                let output = &self.cfg.points[point.0];
                                match (&output.kind, output.possible_origins.as_ref()) {
                                    (CfgPointKind::Borrow { place, .. }, Some(origins))
                                        if place.projections.is_empty() && origins.len() == 1
                                            && origins.iter().all(|origin| matches!(
                                                &self.cfg.facts[origin.0],
                                                ReferenceOrigin::Fresh { allocation, loan }
                                                    if allocation.source == self.source
                                                        && allocation.function_span == self.function_span
                                                        && loan.origin_place.binding == place.binding
                                            )) =>
                                    {
                                        aggregate::CheckedProducerTerminal::Fresh { borrow: *point, descriptor: place.binding.clone() }
                                    }
                                    _ => aggregate::CheckedProducerTerminal::Unknown,
                                }
                            }
                            _ => aggregate::CheckedProducerTerminal::Unknown,
                        };
                        self.aggregate_facts.checked_producer_arms.push((arm.end, terminal));
                        self.aggregate_result.checked_producer_blocks.insert(arm.end, ordinal.0);
                    }
                }
            }
        }
        assert_eq!(then_arm.result.output_points.len(), arity);
        assert_eq!(else_arm.result.output_points.len(), arity);
        let mut result = ReferenceBlockResult {
            scalar: None,
            output_points: Vec::with_capacity(arity),
        };
        for (output, slot) in block.final_outputs().enumerate() {
            assert_eq!(
                (slot.item, slot.output, slot.expression),
                (primary.item, output, primary.expression),
            );
            if matches!(row.types[output], ScalarType::CheckedReference { .. }) {
                result.scalar = Some(ReferenceValue::Uncomputed);
            }
            let point = self.point_with_origins(
                CfgPointKind::ConditionalOutput {
                    then_point: then_arm.result.output_points[output],
                    else_point: else_arm.result.output_points[output],
                },
                slot.span,
                scope,
                None,
            );
            result.output_points.push(point);
        }
        assert_eq!(result.output_points.len(), arity);
        let first = result.output_points[0];
        self.cfg.points[then_arm.end.0].successors.push(first);
        self.cfg.points[else_arm.end.0].successors.push(first);
        Ok(result)
    }

    pub(super) fn expression(
        &mut self,
        expression: &ScalarExpression,
        scope: ReferenceScopeId,
        ordinal: OccurrenceOrdinal,
    ) -> Result<ReferenceValue, ReferenceAnalysisError> {
        self.expression_with_projected_origins(expression, scope, ordinal, false)
    }

    fn expression_with_projected_origins(
        &mut self,
        expression: &ScalarExpression,
        scope: ReferenceScopeId,
        ordinal: OccurrenceOrdinal,
        projected_origins: bool,
    ) -> Result<ReferenceValue, ReferenceAnalysisError> {
        let before = self.cursor;
        let value = self.evaluate_expression(expression, scope, ordinal, projected_origins)?;
        if self.capture_call_points && self.cursor != before {
            if let Some(point) = self.cursor {
                self.proof_points.evaluations.insert(ordinal, point);
            }
        }
        if let Some(point) = self.cursor.filter(|point| Some(*point) != before) {
            if matches!(&self.cfg.points[point.0].kind,
                CfgPointKind::ReadPlace { place: ScalarPlace::Field { base, .. }, pointer_point: Some(_), .. }
                    if matches!(base.as_ref(), ScalarPlace::Dereference { .. }))
                && self.call_sites.structure.checked_types.expressions.get(&ordinal)
                    .is_some_and(aggregate::ordinary_value)
            {
                self.aggregate_facts.scalar_receipt_reads.insert(point);
            }
        }
        if matches!(
            expression,
            ScalarExpression::Member { .. }
                | ScalarExpression::Dereference { .. }
                | ScalarExpression::IndexedRead { .. }
        ) && matches!(
            self.call_sites
                .structure
                .checked_types
                .expressions
                .get(&ordinal),
            Some(ScalarType::RawPointer(_) | ScalarType::Struct(_))
        ) {
            if let Some(point) = self.cursor.filter(|point| Some(*point) != before) {
                if matches!(
                    self.cfg.points[point.0].kind,
                    CfgPointKind::ReadPlace { .. }
                ) {
                    let raw = matches!(self.call_sites.structure.checked_types.expressions.get(&ordinal), Some(ScalarType::RawPointer(_)));
                    self.aggregate_facts.projected_reads.insert(point, raw);
                }
            }
        }
        Ok(value)
    }

    fn evaluate_expression(
        &mut self,
        expression: &ScalarExpression,
        scope: ReferenceScopeId,
        ordinal: OccurrenceOrdinal,
        projected_origins: bool,
    ) -> Result<ReferenceValue, ReferenceAnalysisError> {
        let span = expression_span(expression);
        let parent = OccurrenceParent::Expression(ordinal);
        let calls = self.call_sites;
        match expression {
            ScalarExpression::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                let region = &calls.conditionals[&ordinal];
                assert!(
                    matches!(region, ConditionalRegion::Value { .. }),
                    "expected value conditional at {ordinal:?} in {:?}",
                    self.source
                );
                self.conditional(
                    condition,
                    then_branch,
                    Some(else_branch),
                    span,
                    scope,
                    region,
                    projected_origins,
                )
            }
            ScalarExpression::UnitIf {
                condition,
                then_branch,
                ..
            } => {
                let region = &calls.conditionals[&ordinal];
                assert!(
                    matches!(region, ConditionalRegion::Unit { .. }),
                    "expected unit conditional at {ordinal:?} in {:?}",
                    self.source
                );
                self.conditional(condition, then_branch, None, span, scope, region, false)
            }
            ScalarExpression::Block(block) => {
                let result = self.block_result(block, self.block_ordinal(parent, OccurrenceEdge::BlockBody), false)?;
                let value = match result.scalar {
                    Some(ReferenceValue::Checked(origins)) => {
                        self.point(
                            CfgPointKind::Evaluate(expression.clone()),
                            span,
                            scope,
                            origins.clone(),
                        );
                        ReferenceValue::Checked(origins)
                    }
                    Some(ReferenceValue::Uncomputed) => {
                        self.uncomputed_point(CfgPointKind::Evaluate(expression.clone()), span, scope);
                        ReferenceValue::Uncomputed
                    }
                    _ => {
                        self.point(
                            CfgPointKind::Evaluate(expression.clone()),
                            span,
                            scope,
                            BTreeSet::new(),
                        );
                        ReferenceValue::Other
                    }
                };
                if !matches!(value, ReferenceValue::Other) {
                    if let [output] = result.output_points.as_slice() {
                        self.aggregate_facts.receipt_loan_forwarding.insert(
                            self.cursor.expect("block value"), vec![*output],
                        );
                    }
                }
                Ok(value)
            }
            ScalarExpression::Call { arguments, .. } => {
                let target = self.call_target(expression, ordinal)?;
                #[cfg(any(test, feature = "internal-checker"))]
                if let Some(context) = calls.contextual_calls.as_ref().and_then(|rows| rows.get(&ordinal)) {
                    if target != context.target || self.binding_types.get(&context.binding) != Some(&context.ty) {
                        return Err(self.missing_context(span, ReferenceAnalysisErrorReason::MissingResolvedBinding));
                    }
                }
                let mut address = None;
                let mut checked_release_address = None;
                let mut named_release_binding = None;
                let mut argument_points = Vec::new();
                let signature = calls.checked_call_signatures.get(&ordinal);
                let mut aggregate_arguments = BTreeMap::new();
                let mut array_argument = None;
                let mut raw_arguments = Vec::new();
                for (position, argument) in arguments.iter().enumerate() {
                    let ordinal =
                        self.expression_ordinal(parent, OccurrenceEdge::CallArgument(position));
                    self.expression(argument, scope, ordinal)?;
                    argument_points.push(self.cursor.expect("evaluated call argument"));
                    if position == 0 && target == ResolvedCallTarget::Core(CoreOperationId::Free) {
                        match argument {
                            ScalarExpression::CheckedAddress { .. } => {
                                checked_release_address = self.cursor
                            }
                            ScalarExpression::Name { name, span } => {
                                named_release_binding = match self
                                    .prepared_name_identity(ordinal, *span)?
                                {
                                    Some(PlainNameIdentity::Lexical(binding)) => {
                                        Some(binding.clone())
                                    }
                                    Some(
                                        PlainNameIdentity::Null | PlainNameIdentity::ModuleValue(_),
                                    ) => None,
                                    None => self.names.get(name).cloned(),
                                };
                                if named_release_binding
                                    .as_ref()
                                    .is_some_and(|binding| self.checked.contains(binding))
                                {
                                    checked_release_address = self.cursor;
                                }
                            }
                            _ => {}
                        }
                    }
                    if position == 0
                        && matches!(
                            target,
                            ResolvedCallTarget::Core(
                                CoreOperationId::Invalidate | CoreOperationId::Rebind
                            )
                        )
                    {
                        address = self.cursor;
                    }
                    let read = self.cursor;
                    self.move_value(argument, scope, ordinal)?;
                    let parameter = signature.and_then(|signature| signature.parameters.get(position));
                    if matches!(parameter, Some(ScalarType::RawPointer(_))) {
                        raw_arguments.push(position);
                    }
                    if position == 0 && matches!(parameter, Some(ScalarType::RuntimeArray { .. })) {
                        array_argument = self.cursor.filter(|point| Some(*point) != read)
                            .and_then(|point| match &self.cfg.points[point.0].kind {
                                CfgPointKind::Move { place, ty, owner }
                                    if place.projections.is_empty() && &place.binding == owner
                                        && parameter.is_some_and(|parameter| aggregate::same_runtime_array_type(ty, parameter)) =>
                                    Some((point, owner.clone())),
                                _ => None,
                            });
                    }
                    if matches!(parameter, Some(ScalarType::Struct(_))) {
                        let whole_move = self.cursor.filter(|moved| {
                            Some(*moved) != read && matches!(&self.cfg.points[moved.0].kind,
                                CfgPointKind::Move { place, .. } if place.projections.is_empty())
                        });
                        let input = if let Some(moved) = whole_move {
                            aggregate::ArgumentProvenance::WholeMove(moved)
                        } else if let Some(producer) = read.filter(|point| {
                            matches!(argument, ScalarExpression::Call { .. })
                                && self.aggregate_facts.calls.get(point) == Some(&ordinal)
                        }) {
                            self.aggregate_facts.temporary_arguments.insert(producer);
                            aggregate::ArgumentProvenance::Immediate(producer)
                        } else {
                            aggregate::ArgumentProvenance::Unmoved
                        };
                        aggregate_arguments.insert(position, input);
                    }
                }
                if let ResolvedCallTarget::Core(
                    operation @ (CoreOperationId::Invalidate | CoreOperationId::Rebind),
                ) = &target
                {
                    let address_point = address.expect("validated core address argument point");
                    let inputs = match operation {
                        CoreOperationId::Invalidate => InvalidationInputs::Invalidate,
                        CoreOperationId::Rebind => InvalidationInputs::Rebind {
                            raw_address: arguments[1].clone(),
                            raw_span: SourceSpan::new(
                                self.source.clone(),
                                expression_span(&arguments[1]),
                            ),
                            length: arguments[2].clone(),
                            length_span: SourceSpan::new(
                                self.source.clone(),
                                expression_span(&arguments[2]),
                            ),
                        },
                        _ => unreachable!("invalidation operation"),
                    };
                    self.point(
                        CfgPointKind::Invalidate {
                            address_point,
                            candidates: Vec::new(),
                            operation: *operation,
                            address_span: SourceSpan::new(
                                self.source.clone(),
                                expression_span(&arguments[0]),
                            ),
                            inputs,
                        },
                        span,
                        scope,
                        BTreeSet::new(),
                    );
                }
                if target == ResolvedCallTarget::Core(CoreOperationId::Free) {
                    if let Some(address_point) = checked_release_address {
                        self.point(
                            CfgPointKind::Release {
                                target: ReleaseTarget::Checked {
                                    address_point,
                                    candidates: Vec::new(),
                                    address_span: SourceSpan::new(
                                        self.source.clone(),
                                        expression_span(&arguments[0]),
                                    ),
                                },
                            },
                            span,
                            scope,
                            BTreeSet::new(),
                        );
                    } else if let [ScalarExpression::Name {
                        name: place_name,
                        span: argument_span,
                    }] = arguments.as_slice()
                    {
                        let binding = named_release_binding
                            .ok_or_else(|| self.missing_binding(place_name, *argument_span))?;
                        self.point(
                            CfgPointKind::Release {
                                target: ReleaseTarget::Raw { binding },
                            },
                            span,
                            scope,
                            BTreeSet::new(),
                        );
                    }
                }
                let cast_origins = match (&target, expression) {
                    (
                        ResolvedCallTarget::Core(CoreOperationId::PointerCast),
                        ScalarExpression::Call { type_arguments, .. },
                    ) => match type_arguments.as_slice() {
                        [argument] => match &argument.ty {
                            ScalarType::CheckedReference { mutability, .. } => {
                                Some(self.pointer_cast_origins(
                                    &arguments[0],
                                    self.expression_ordinal(
                                        parent,
                                        OccurrenceEdge::CallArgument(0),
                                    ),
                                    *mutability,
                                    span,
                                )?)
                            }
                            _ => None,
                        },
                        _ => None,
                    },
                    _ => None,
                };
                let read_call = if self.aggregate_facts.tracks_read_sources() {
                    match (&target, signature) {
                        (ResolvedCallTarget::ModuleCallable { .. }, Some(_)) if !raw_arguments.is_empty() =>
                            Some(aggregate::ReadCall::Direct),
                        (ResolvedCallTarget::Core(CoreOperationId::Load), Some(signature))
                            if raw_arguments.as_slice() == [0] && arguments.len() == 1
                                && matches!(signature.outputs.outputs.as_slice(), [out] if aggregate::ordinary_value(&out.ty)) =>
                            Some(aggregate::ReadCall::Load),
                        (ResolvedCallTarget::Core(CoreOperationId::Offset), Some(signature))
                            if raw_arguments.as_slice() == [0] && arguments.len() == 2
                                && matches!(signature.parameters.as_slice(), [ScalarType::RawPointer(_), ScalarType::I64])
                                && matches!(signature.outputs.outputs.as_slice(), [out] if out.ty == signature.parameters[0]) =>
                            Some(aggregate::ReadCall::Offset),
                        _ => None,
                    }
                } else {
                    None
                };
                if read_call.is_some() {
                    self.aggregate_facts.read_consumers.extend(raw_arguments.iter().map(|&slot| argument_points[slot]));
                }
                let call = CfgPointKind::Call {
                    expression: expression.clone(),
                    output: 0,
                    target,
                    argument_points,
                };
                let carries_struct_result = calls
                    .checked_call_signatures
                    .get(&ordinal)
                    .is_some_and(|signature| {
                        matches!(
                            signature.outputs.outputs.as_slice(),
                            [ScalarOutput {
                                ty: ScalarType::Struct(_),
                                ..
                            }]
                        )
                    });
                let array_call = array_argument.is_some() && matches!(&calls.named_place_roots, NamedPlaceRootFacts::Prepared(_))
                    && matches!(&call, CfgPointKind::Call {
                    target: ResolvedCallTarget::ModuleCallable { .. }, ..
                }) && signature.is_some_and(|signature| {
                    aggregate::array_roundtrip_signature(&signature.parameters, &signature.outputs)
                });
                let neutral_array_call = array_call && matches!(&call, CfgPointKind::Call {
                    target: ResolvedCallTarget::ModuleCallable { concrete: ConcreteCallSelection::Declaration, .. }, ..
                }) && signature.is_some_and(|signature|
                    aggregate::neutral_array_signature(&signature.parameters, &signature.outputs));
                let id = self.point_with_origins(call, span, scope, cast_origins.clone());
                if let Some((moved, binding)) = array_argument.filter(|_| array_call) {
                    self.aggregate_facts.array_calls.insert(id, (ordinal, moved, binding));
                    if neutral_array_call {
                        self.aggregate_facts.neutral_array_calls.insert(id);
                    }
                }
                if carries_struct_result {
                    self.aggregate_facts.calls.insert(id, ordinal);
                }
                if !aggregate_arguments.is_empty() {
                    for (&slot, &provenance) in &aggregate_arguments {
                        self.aggregate_result.inputs.entry((id, ordinal.0, slot, provenance)).or_default();
                    }
                    self.aggregate_facts.input_moves.insert(id, (ordinal, aggregate_arguments));
                }
                if !raw_arguments.is_empty() {
                    self.aggregate_facts.raw_calls.insert(id, (raw_arguments, calls.declared_unsafe_calls.contains(&ordinal.0)));
                }
                if let Some(read_call) = read_call {
                    self.aggregate_facts.read_calls.insert(id, read_call);
                }
                if self.capture_call_points {
                    let previous = self.cfg.primary_call_points.insert(ordinal, id);
                    assert!(previous.is_none(), "duplicate CFG call for {ordinal:?}");
                }
                Ok(cast_origins.map_or(ReferenceValue::Uncomputed, ReferenceValue::Checked))
            }
            ScalarExpression::Binary {
                operator,
                left,
                right,
                ..
            } => {
                let mut checked_comparison = None;
                if matches!(operator, BinaryOperator::And | BinaryOperator::Or) {
                    let region = &calls.short_circuits[&ordinal];
                    self.expression(left, scope, region.left)?;
                    self.expression(right, scope, region.right)?;
                } else {
                    let left_ordinal = self.expression_ordinal(parent, OccurrenceEdge::BinaryLeft);
                    let right_ordinal = self.expression_ordinal(parent, OccurrenceEdge::BinaryRight);
                    self.expression(left, scope, left_ordinal)?;
                    let left_point = self.cursor.expect("evaluated left scalar operand");
                    self.expression(right, scope, right_ordinal)?;
                    if self.aggregate_facts.tracks_read_sources()
                        && matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual)
                    {
                        let right_point = self.cursor.expect("evaluated right scalar operand");
                        for (view, ordinal, null) in [(left_point, left_ordinal, right_point), (right_point, right_ordinal, left_point)] {
                            if self.aggregate_facts.raw_nulls.contains(&null)
                                && matches!(calls.structure.checked_types.expressions.get(&ordinal), Some(ScalarType::RawPointer(_)))
                            {
                                self.aggregate_facts.read_consumers.insert(view);
                            }
                        }
                    }
                    if calls.call_occurrences.len() == 2
                        && self.aggregate_facts.passive_checked_comparisons.len() < 3
                        && matches!(self.proof_points.backing_descriptor_install, ScalarDescriptorCandidates::One(..))
                        && matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual)
                    {
                        let right_point = self.cursor.expect("evaluated right scalar operand");
                        for (view, view_ordinal, null_expression, null_ordinal) in [
                            (left_point, left_ordinal, right.as_ref(), right_ordinal),
                            (right_point, right_ordinal, left.as_ref(), left_ordinal),
                        ] {
                            if matches!(&self.cfg.points[view.0].kind, CfgPointKind::Read { .. })
                                && matches!(calls.structure.checked_types.expressions.get(&view_ordinal),
                                    Some(ScalarType::CheckedReference { mutability: ScalarReferenceMutability::Shared, inner })
                                        if aggregate::ordinary_value(inner))
                            {
                                if let ScalarExpression::Name { span, .. } = null_expression {
                                    if matches!(self.prepared_name_identity(null_ordinal, *span)?, Some(PlainNameIdentity::Null)) {
                                        checked_comparison = Some((view, *operator == BinaryOperator::NotEqual));
                                    }
                                }
                            }
                        }
                    }
                }
                let point = self.point(
                    CfgPointKind::Evaluate(expression.clone()),
                    span,
                    scope,
                    BTreeSet::new(),
                );
                if let Some(comparison) = checked_comparison {
                    self.aggregate_facts.passive_checked_comparisons.insert(point, comparison);
                }
                Ok(ReferenceValue::Other)
            }
            ScalarExpression::ValueField { receiver, .. } => {
                self.expression_child(receiver, scope, parent, OccurrenceEdge::ValueFieldReceiver)?;
                self.point(CfgPointKind::Evaluate(expression.clone()), span, scope, BTreeSet::new());
                Ok(ReferenceValue::Other)
            }
            ScalarExpression::Unary { operand, .. } => {
                self.expression_child(operand, scope, parent, OccurrenceEdge::UnaryOperand)?;
                self.point(
                    CfgPointKind::Evaluate(expression.clone()),
                    span,
                    scope,
                    BTreeSet::new(),
                );
                Ok(ReferenceValue::Other)
            }
            ScalarExpression::ArrayLiteral { elements, .. } => {
                let track_raw = !self.aggregate_facts.raw_formals.is_empty() || !self.aggregate_facts.formals.is_empty();
                let mut operands = Vec::new();
                let mut checked_inputs = Vec::new();
                for (position, element) in elements.iter().enumerate() {
                    let ordinal =
                        self.expression_ordinal(parent, OccurrenceEdge::AggregateElement(position));
                    let before = self.cursor;
                    self.expression(element, scope, ordinal)?;
                    if let Some(point) = self.cursor.filter(|point| Some(*point) != before) {
                        match calls.structure.checked_types.expressions.get(&ordinal) {
                            Some(ScalarType::RawPointer(_) | ScalarType::Struct(_)) if track_raw => operands.push(point),
                            Some(ScalarType::CheckedReference { .. }) => checked_inputs.push(point),
                            _ => {}
                        }
                    }
                    self.move_value(element, scope, ordinal)?;
                }
                let point = self.point(
                    CfgPointKind::Evaluate(expression.clone()),
                    span,
                    scope,
                    BTreeSet::new(),
                );
                if !operands.is_empty() {
                    self.aggregate_facts.opaque_container_inputs.insert(point, operands);
                }
                if !checked_inputs.is_empty() {
                    self.aggregate_facts.receipt_loan_sinks.insert(point, checked_inputs);
                }
                Ok(ReferenceValue::Other)
            }
            ScalarExpression::Utf8 { .. } => {
                let id = self.point(CfgPointKind::Evaluate(expression.clone()), span, scope, BTreeSet::new());
                if matches!(calls.structure.checked_types.expressions.get(&ordinal), Some(ScalarType::Struct(_))) {
                    self.aggregate_facts.plain_literals.insert(id);
                }
                Ok(ReferenceValue::Other)
            }
            ScalarExpression::StructLiteral { fields, .. } => {
                let mut inputs = Vec::new();
                let mut checked_inputs = Vec::new();
                let structure_id = match calls.structure.checked_types.expressions.get(&ordinal) {
                    Some(ScalarType::Struct(id)) => Some(id),
                    _ => None,
                };
                let mut plain = structure_id.is_some();
                let mut null_view = false;
                let mut carrier = structure_id.is_some();
                let mut raw_fields = 0;
                let mut nullable = structure_id.is_some() && self.aggregate_facts.local_array_copy_allocation.is_some();
                let mut nullable_read = None;
                for (position, field) in fields.iter().enumerate() {
                    let ordinal =
                        self.expression_ordinal(parent, OccurrenceEdge::AggregateField(position));
                    let before = self.cursor;
                    self.expression(&field.value, scope, ordinal)?;
                    let member = calls.structure.literal_fields.get(&ordinal);
                    let member_type = calls.structure.checked_types.expressions.get(&ordinal);
                    if carrier {
                        carrier = member.is_some_and(|field| Some(&field.structure) == structure_id)
                            && member_type.is_some_and(|ty| match ty {
                                ScalarType::RawPointer(_) => { raw_fields += 1; true }
                                ty => aggregate::ordinary_value(ty),
                            });
                    }
                    if nullable {
                        nullable = match (member, member_type, &field.value) {
                            (Some(member), Some(ScalarType::RawPointer(_)), ScalarExpression::Name { span, .. })
                                if Some(&member.structure) == structure_id && nullable_read.is_none() =>
                            {
                                let point = self.cursor.filter(|point| Some(*point) != before);
                                match (point, self.prepared_name_identity(ordinal, *span)?) {
                                    (Some(point), Some(PlainNameIdentity::Lexical(binding)))
                                        if matches!(&self.cfg.points[point.0].kind, CfgPointKind::Read { binding: actual } if actual == binding) =>
                                    {
                                        nullable_read = Some(binding.clone());
                                        true
                                    }
                                    _ => false,
                                }
                            }
                            (Some(member), Some(ty), ScalarExpression::Name { span, .. })
                                if Some(&member.structure) == structure_id && aggregate::ordinary_value(ty) =>
                                matches!(self.prepared_name_identity(ordinal, *span)?, Some(PlainNameIdentity::Lexical(_))),
                            (Some(member), Some(ty), ScalarExpression::Boolean { .. } | ScalarExpression::Char { .. }
                                | ScalarExpression::Integer { .. } | ScalarExpression::Float { .. })
                                if Some(&member.structure) == structure_id => aggregate::ordinary_value(ty),
                            _ => false,
                        };
                    }
                    if plain {
                        plain = match (&field.value, member.filter(|field| Some(&field.structure) == structure_id).and(member_type)) {
                            (ScalarExpression::Name { span, .. }, Some(ScalarType::RawPointer(_)))
                                if matches!(self.prepared_name_identity(ordinal, *span)?, Some(PlainNameIdentity::Null)) => {
                                null_view = true;
                                true
                            }
                            (ScalarExpression::Boolean { .. } | ScalarExpression::Char { .. } |
                             ScalarExpression::Integer { .. } | ScalarExpression::Float { .. }, Some(ty)) => aggregate::ordinary_value(ty),
                            _ => false,
                        };
                    }
                    if matches!(member_type, Some(ScalarType::CheckedReference { .. })) {
                        if let Some(point) = self.cursor.filter(|point| Some(*point) != before) {
                            checked_inputs.push(point);
                        }
                    }
                    if matches!(member_type, Some(ScalarType::RawPointer(_) | ScalarType::Struct(_))) {
                        if member.is_some() {
                            if let Some(point) = self.cursor.filter(|point| Some(*point) != before)
                            {
                                inputs.push((ordinal, point));
                            }
                        }
                    }
                    self.move_value(&field.value, scope, ordinal)?;
                }
                let literal = self.point(
                    CfgPointKind::Evaluate(expression.clone()),
                    span,
                    scope,
                    BTreeSet::new(),
                );
                if !checked_inputs.is_empty() {
                    self.aggregate_facts.receipt_loan_sinks.insert(literal, checked_inputs);
                }
                if let Some(read) = nullable_read.filter(|_| nullable && carrier && raw_fields == 1) {
                    self.aggregate_facts.checked_nullable_literals.insert(literal, read);
                }
                if carrier && raw_fields == 1 {
                    self.aggregate_facts.carrier_literals.insert(literal);
                }
                if plain && null_view {
                    self.aggregate_facts.plain_literals.insert(literal);
                    if self.aggregate_facts.local_array_copy_allocation.is_some() {
                        self.aggregate_facts.checked_backing_free_literals.insert(literal);
                    }
                } else if plain {
                    self.aggregate_facts.scalar_cells.insert(literal);
                } else if !inputs.is_empty() {
                    self.aggregate_facts.literals.insert(literal, inputs);
                }
                Ok(ReferenceValue::Other)
            }
            ScalarExpression::Dereference { place, .. }
            | ScalarExpression::IndexedRead { place, .. } => self.checked_place_read(
                place,
                expression,
                span,
                scope,
                CheckedReadSource::Place(
                    self.place_ordinal(parent, OccurrenceEdge::ExpressionPlace),
                ),
            ),
            ScalarExpression::RawAddress { place, .. } => {
                let place_ordinal = self.place_ordinal(parent, OccurrenceEdge::ExpressionPlace);
                self.place_expressions(place, scope, place_ordinal)?;
                self.check_raw_address_access(place, place_ordinal, span, scope)?;
                let value = self.point(
                    CfgPointKind::Evaluate(expression.clone()),
                    span,
                    scope,
                    BTreeSet::new(),
                );
                let root = self.place_root(place, place_ordinal);
                if let Some(&pointer) = self.dereference_points.get(&root.ordinal) {
                    self.aggregate_facts.receipt_loan_sinks.insert(value, vec![pointer]);
                } else if let ScalarPlace::Name { span, .. } = root.place {
                    if let Some(PreparedPlaceRoot::Lexical(binding)) =
                        self.prepared_place_root(root.ordinal, *span)?
                    {
                        if self.checked.contains(binding) {
                            self.aggregate_facts.receipt_loan_address_sinks.insert(value, binding.clone());
                        }
                    }
                }
                if !self.aggregate_facts.allocations.is_empty() || !self.aggregate_facts.plain_literals.is_empty()
                    || !self.aggregate_facts.formals.is_empty() || !self.aggregate_facts.raw_formals.is_empty()
                    || self.aggregate_facts.array_formal.is_some() {
                    let root = self.place_root(place, place_ordinal);
                    if let ScalarPlace::Name { span, .. } = root.place {
                        if let Some(PreparedPlaceRoot::Lexical(binding)) =
                            self.prepared_place_root(root.ordinal, *span)?
                        {
                            if !self.aggregate_facts.plain_literals.is_empty() {
                                self.aggregate_facts.plain_aliases.insert(value, binding.clone());
                            }
                            if !self.aggregate_facts.formals.is_empty() || !self.aggregate_facts.raw_formals.is_empty() {
                                self.aggregate_facts.raw_addresses.insert(value, (binding.clone(), matches!(place, ScalarPlace::Name { .. })));
                            }
                            if self.aggregate_facts.array_formal.as_ref() == Some(binding) {
                                self.aggregate_result.array_invalid = true;
                            }
                            if let Some(&base) = self.aggregate_facts.allocations.get(binding) {
                                self.aggregate_facts.views.insert(value, base);
                            }
                        }
                    }
                }
                Ok(ReferenceValue::Other)
            }
            ScalarExpression::Member {
                receiver,
                name,
                receiver_span,
                ..
            } => {
                let member = match self.prepared_member_identity(ordinal, span)? {
                    Some(PreparedMemberIdentity::Lexical { binding, field }) => {
                        if !self.binding_types.contains_key(binding) {
                            return Err(self.missing_context(
                                span,
                                ReferenceAnalysisErrorReason::MissingResolvedBinding,
                            ));
                        }
                        let ty = self.checked_member_type(ordinal, span)?;
                        Some((field, CheckedReadSource::PreparedMember { binding, ty }))
                    }
                    Some(PreparedMemberIdentity::ModuleDirect { .. } | PreparedMemberIdentity::Other) => None,
                    None => match self
                        .names
                        .get(receiver)
                        .and_then(|binding| self.binding_types.get(binding))
                    {
                        Some(ScalarType::Struct(id)) => Some((
                            &self.raw_member_field(id, name, span)?.id,
                            CheckedReadSource::SyntheticMember,
                        )),
                        _ => None,
                    },
                };
                if let Some((field, source)) = member {
                    let place = synthetic_member_place(receiver, *receiver_span, field, span);
                    return self.checked_place_read(&place, expression, span, scope, source);
                }
                self.point(
                    CfgPointKind::Evaluate(expression.clone()),
                    span,
                    scope,
                    BTreeSet::new(),
                );
                Ok(ReferenceValue::Other)
            }
            ScalarExpression::Contextual { binding, .. } => {
                let prepared = self.prepared_name_identity(ordinal, span)?;
                if !matches!(prepared, Some(PlainNameIdentity::Lexical(id)) if id == binding)
                    || !self.binding_types.contains_key(binding)
                {
                    return Err(self.missing_context(span, ReferenceAnalysisErrorReason::MissingResolvedBinding));
                }
                self.read_checked_place_root(binding, span, scope);
                self.point(CfgPointKind::Evaluate(expression.clone()), span, scope, BTreeSet::new());
                Ok(ReferenceValue::Other)
            }
            ScalarExpression::Name { name, .. } => {
                let identity = self.prepared_name_identity(ordinal, span)?;
                let canonical_null = matches!(identity, Some(PlainNameIdentity::Null));
                if canonical_null || (identity.is_none() && name == "null")
                {
                    let id = self.intern(ReferenceOrigin::Null { span });
                    if self.independent_checked_query && canonical_null {
                        self.checked_result_origins.insert(id);
                    }
                    let origins = BTreeSet::from([id]);
                    let point = self.point(
                        CfgPointKind::Evaluate(expression.clone()),
                        span,
                        scope,
                        origins.clone(),
                    );
                    if canonical_null {
                        if self.aggregate_facts.tracks_read_sources() {
                            self.aggregate_facts.raw_nulls.insert(point);
                        }
                        if self.aggregate_facts.local_array_copy_allocation.is_some() {
                            self.aggregate_facts.local_array_nulls.insert(point);
                        }
                    }
                    return Ok(ReferenceValue::Checked(origins));
                }
                if matches!(identity, Some(PlainNameIdentity::ModuleValue(_)))
                    || (identity.is_none()
                        && self.module_names.contains(name)
                        && !self.names.contains_key(name))
                {
                    self.point(
                        CfgPointKind::Evaluate(expression.clone()),
                        span,
                        scope,
                        BTreeSet::new(),
                    );
                    return Ok(ReferenceValue::Other);
                }
                let binding = match identity {
                    Some(PlainNameIdentity::Lexical(binding)) => {
                        if !self.binding_types.contains_key(binding) {
                            return Err(self.missing_context(
                                span,
                                ReferenceAnalysisErrorReason::MissingResolvedBinding,
                            ));
                        }
                        binding.clone()
                    }
                    None => self.binding(name, span)?,
                    _ => unreachable!("null and module name reads handled above"),
                };
                if self.checked.contains(&binding) {
                    if self.origins.contains_key(&binding) {
                        let origins = self.required(&binding, span)?;
                        self.point(CfgPointKind::Read { binding }, span, scope, origins.clone());
                        Ok(ReferenceValue::Checked(origins))
                    } else {
                        self.uncomputed_point(CfgPointKind::Read { binding }, span, scope);
                        Ok(ReferenceValue::Uncomputed)
                    }
                } else {
                    self.point(CfgPointKind::Read { binding }, span, scope, BTreeSet::new());
                    Ok(ReferenceValue::Other)
                }
            }
            ScalarExpression::CheckedAddress {
                mutability, place, ..
            } => {
                let place_ordinal = self.place_ordinal(parent, OccurrenceEdge::ExpressionPlace);
                let root = self.place_root(place, place_ordinal);
                let mut reborrow = None;
                let parents = match root.place {
                    ScalarPlace::Dereference { pointer, .. } => {
                        let pointer_ordinal = self.expression_ordinal(
                            OccurrenceParent::Place(root.ordinal),
                            OccurrenceEdge::DereferencePointer,
                        );
                        let ReferenceValue::Checked(origins) =
                            self.expression(pointer, scope, pointer_ordinal)?
                        else {
                            let binding = match pointer.as_ref() {
                                ScalarExpression::Name { name, span } => {
                                    self.named_expression_binding(name, *span, pointer_ordinal)?
                                }
                                _ => return Err(self.missing_context(
                                    span,
                                    ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                                )),
                            };
                            return Err(self.missing_origin(
                                span,
                                binding,
                                ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                            ));
                        };
                        reborrow = self.cursor;
                        Some(origins)
                    }
                    _ => None,
                };
                self.place_indices(place, scope, place_ordinal)?;
                let parent_ids = match &parents {
                    Some(ids) => ids.iter().copied().map(Some).collect::<Vec<_>>(),
                    None => vec![None],
                };
                let mut origins = BTreeSet::new();
                for parent_id in parent_ids {
                    let parent = parent_id.map(|id| self.cfg.facts[id.0].clone());
                    if let Some(
                        ReferenceOrigin::Null { span: origin_span }
                        | ReferenceOrigin::Invalid { origin_span, .. },
                    ) = &parent
                    {
                        let id = self.intern(ReferenceOrigin::Invalid {
                            origin_span: *origin_span,
                            conflict_span: span,
                        });
                        origins.insert(id);
                        self.point(
                            CfgPointKind::Evaluate(expression.clone()),
                            span,
                            scope,
                            BTreeSet::from([id]),
                        );
                        continue;
                    }
                    let (binding, declaration_span, declaration_block, parent_loan) =
                        match (root.place, &parent) {
                            (
                                ScalarPlace::Name {
                                    name,
                                    span: name_span,
                                },
                                _,
                            ) => {
                                let binding =
                                    self.named_place_binding(name, *name_span, root.ordinal)?;
                                (
                                    binding.clone(),
                                    binding.declaration_span,
                                    binding.block_span,
                                    None,
                                )
                            }
                            (
                                ScalarPlace::Dereference { .. },
                                Some(
                                    ReferenceOrigin::Fresh { loan, .. }
                                    | ReferenceOrigin::BorrowedFrom { loan, .. },
                                ),
                            ) => (
                                loan.origin_place.binding.clone(),
                                loan.origin_place.declaration_span,
                                loan.origin_place.block_span,
                                Some(loan.clone()),
                            ),
                            _ => {
                                return Err(self.missing_context(
                                    span,
                                    ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                                ));
                            }
                        };
                    let mut projections = Vec::new();
                    collect_reference_projections(place, parent_loan.as_ref(), &mut projections);
                    let loan = ReferenceLoanId {
                        mode: *mutability,
                        origin_place: ReferencePlaceId {
                            source: self.source.clone(),
                            function_span: self.function_span,
                            declaration_span,
                            block_span: declaration_block,
                            binding,
                            projections,
                            place: place.clone(),
                        },
                        creation_span: span,
                        parent: parent_loan.map(Box::new),
                    };
                    let local_result = self.independent_checked_query && parent.is_none()
                        && *mutability == ScalarReferenceMutability::Shared
                        && loan.origin_place.projections.is_empty()
                        && matches!(place, ScalarPlace::Name { .. })
                        && self.checked_scalar_storage.contains(&loan.origin_place.binding);
                    let fact = match parent {
                        Some(ReferenceOrigin::BorrowedFrom { parameter, .. }) => {
                            ReferenceOrigin::BorrowedFrom {
                                parameter,
                                loan: loan.clone(),
                            }
                        }
                        Some(ReferenceOrigin::Fresh { allocation, .. }) => ReferenceOrigin::Fresh {
                            allocation,
                            loan: loan.clone(),
                        },
                        None => ReferenceOrigin::Fresh {
                            allocation: ReturnedAllocationId {
                                source: self.source.clone(),
                                function_span: self.function_span,
                                declaration_span,
                                creation_span: span,
                            },
                            loan: loan.clone(),
                        },
                        Some(ReferenceOrigin::Null { .. } | ReferenceOrigin::Invalid { .. }) => {
                            unreachable!()
                        }
                    };
                    let id = self.intern(fact);
                    if local_result {
                        self.checked_result_origins.insert(id);
                    }
                    origins.insert(id);
                    self.point(
                        CfgPointKind::Borrow {
                            place: loan.origin_place.clone(),
                            loan,
                        },
                        span,
                        scope,
                        BTreeSet::from([id]),
                    );
                }
                if let (Some(operand), Some(value)) = (reborrow, self.cursor) {
                    if value != operand {
                        self.aggregate_facts.receipt_loan_sinks.insert(value, vec![operand]);
                    }
                }
                Ok(ReferenceValue::Checked(origins))
            }
            _ => {
                self.point(
                    CfgPointKind::Evaluate(expression.clone()),
                    span,
                    scope,
                    BTreeSet::new(),
                );
                Ok(ReferenceValue::Other)
            }
        }
    }

    fn place_expressions(
        &mut self,
        place: &ScalarPlace,
        scope: ReferenceScopeId,
        ordinal: OccurrenceOrdinal,
    ) -> Result<(), ReferenceAnalysisError> {
        self.place_expressions_with_binding(place, scope, ordinal, None)
    }

    fn check_raw_address_access(
        &mut self,
        place: &ScalarPlace,
        ordinal: OccurrenceOrdinal,
        span: ByteSpan,
        scope: ReferenceScopeId,
    ) -> Result<(), ReferenceAnalysisError> {
        let ScalarPlace::Dereference { pointer, .. } = place else {
            return Ok(());
        };
        if !matches!(self.call_sites.plain_names, PlainNameFacts::Prepared(_)) {
            return Ok(());
        }
        let pointer_ordinal = self.expression_ordinal(
            OccurrenceParent::Place(ordinal),
            OccurrenceEdge::DereferencePointer,
        );
        let pointer_type = self
            .call_sites
            .structure
            .checked_types
            .expressions
            .get(&pointer_ordinal)
            .ok_or_else(|| {
                self.missing_context(
                    expression_span(pointer),
                    ReferenceAnalysisErrorReason::MissingCheckedExpressionResult {
                        ordinal: pointer_ordinal.0,
                    },
                )
            })?;
        if matches!(pointer_type, ScalarType::CheckedReference { .. }) {
            self.point(
                CfgPointKind::ReadPlace {
                    place: place.clone(),
                    pointer_point: Some(self.dereference_points[&ordinal]),
                    candidates: Vec::new(),
                    reads_origin: false,
                },
                span,
                scope,
                BTreeSet::new(),
            );
        }
        Ok(())
    }

    fn place_expressions_with_binding(
        &mut self,
        place: &ScalarPlace,
        scope: ReferenceScopeId,
        ordinal: OccurrenceOrdinal,
        root_binding: Option<&ReferenceBindingId>,
    ) -> Result<(), ReferenceAnalysisError> {
        let parent = OccurrenceParent::Place(ordinal);
        match place {
            ScalarPlace::Contextual { binding, span, .. } => self.read_checked_place_root(binding, *span, scope),
            ScalarPlace::Name { name, span } => {
                if let Some(binding) = root_binding {
                    self.read_checked_place_root(binding, *span, scope);
                } else {
                    match self.prepared_place_root(ordinal, *span)? {
                        Some(PreparedPlaceRoot::Lexical(binding)) => {
                            self.read_checked_place_root(binding, *span, scope);
                        }
                        Some(PreparedPlaceRoot::NonLexical) => {}
                        None => self.place_name(name, *span, scope)?,
                    }
                }
            }
            ScalarPlace::Dereference { pointer, .. } => {
                self.expression_child(pointer, scope, parent, OccurrenceEdge::DereferencePointer)?;
                let ScalarPlace::Dereference { span, .. } = place else {
                    unreachable!()
                };
                let point = self.cursor.ok_or_else(|| {
                    self.missing_context(
                        *span,
                        ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                    )
                })?;
                self.dereference_points.insert(ordinal, point);
            }
            ScalarPlace::Field { base, .. } => self.place_expressions_with_binding(
                base,
                scope,
                self.place_ordinal(parent, OccurrenceEdge::PlaceBase),
                root_binding,
            )?,
            ScalarPlace::Index { base, index, .. } => {
                self.place_expressions_with_binding(
                    base,
                    scope,
                    self.place_ordinal(parent, OccurrenceEdge::PlaceBase),
                    root_binding,
                )?;
                self.expression_child(index, scope, parent, OccurrenceEdge::PlaceIndex)?;
            }
        }
        Ok(())
    }

    fn read_checked_place_root(
        &mut self,
        binding: &ReferenceBindingId,
        span: ByteSpan,
        scope: ReferenceScopeId,
    ) {
        if self.checked.contains(binding) {
            self.point(
                CfgPointKind::Read {
                    binding: binding.clone(),
                },
                span,
                scope,
                BTreeSet::new(),
            );
        }
    }

    fn place_name(
        &mut self,
        name: &str,
        span: ByteSpan,
        scope: ReferenceScopeId,
    ) -> Result<(), ReferenceAnalysisError> {
        if self.names.contains_key(name) && self.checked.contains(&self.binding(name, span)?) {
            let binding = self.binding(name, span)?;
            self.point(CfgPointKind::Read { binding }, span, scope, BTreeSet::new());
        } else if !self.names.contains_key(name) && !self.module_names.contains(name) {
            return Err(
                self.missing_context(span, ReferenceAnalysisErrorReason::MissingResolvedBinding)
            );
        }
        Ok(())
    }

    fn read_place_expressions(
        &mut self,
        place: &ScalarPlace,
        scope: ReferenceScopeId,
        source: CheckedReadSource<'_>,
    ) -> Result<(), ReferenceAnalysisError> {
        match source {
            CheckedReadSource::Place(ordinal) => self.place_expressions(place, scope, ordinal),
            CheckedReadSource::SyntheticMember => {
                let ScalarPlace::Field { base, .. } = place else {
                    unreachable!("synthetic member field")
                };
                let ScalarPlace::Name { name, span } = base.as_ref() else {
                    unreachable!("synthetic member receiver")
                };
                self.place_name(name, *span, scope)
            }
            CheckedReadSource::PreparedMember { binding, .. } => {
                let ScalarPlace::Name { span, .. } = reference_root(place) else {
                    unreachable!("synthetic member receiver")
                };
                if self.checked.contains(binding) {
                    self.point(
                        CfgPointKind::Read {
                            binding: binding.clone(),
                        },
                        *span,
                        scope,
                        BTreeSet::new(),
                    );
                }
                Ok(())
            }
        }
    }

    fn checked_place_read(
        &mut self,
        place: &ScalarPlace,
        expression: &ScalarExpression,
        span: ByteSpan,
        scope: ReferenceScopeId,
        source: CheckedReadSource<'_>,
    ) -> Result<ReferenceValue, ReferenceAnalysisError> {
        let canonical_root = match source {
            CheckedReadSource::Place(ordinal) => Some(self.place_root(place, ordinal)),
            _ => None,
        };
        let root = canonical_root
            .as_ref()
            .map_or_else(|| reference_root(place), |root| root.place);
        let prepared = matches!(source, CheckedReadSource::Place(_))
            && matches!(
                self.call_sites.named_place_roots,
                NamedPlaceRootFacts::Prepared(_)
            );
        let mut root_binding = None;
        let module_root = if prepared {
            match self.prepared_read_root(canonical_root.as_ref().unwrap())? {
                Some(PreparedPlaceRoot::Lexical(binding)) => {
                    root_binding = Some(binding);
                    false
                }
                Some(PreparedPlaceRoot::NonLexical) => true,
                None => false,
            }
        } else {
            !matches!(source, CheckedReadSource::PreparedMember { .. })
                && matches!(root, ScalarPlace::Name { name, .. }
                    if self.module_names.contains(name) && !self.names.contains_key(name))
        };
        if module_root {
            self.point(
                CfgPointKind::Evaluate(expression.clone()),
                span,
                scope,
                BTreeSet::new(),
            );
            return Ok(ReferenceValue::Other);
        }
        let reads_checked_value = match source {
            CheckedReadSource::PreparedMember { ty, .. } => {
                matches!(ty, ScalarType::CheckedReference { .. })
            }
            CheckedReadSource::Place(ordinal) if prepared => matches!(
                self.prepared_read_place_type(ordinal, place)?,
                ScalarType::CheckedReference { .. }
            ),
            _ => matches!(
                self.raw_indexed_move_type(place)?,
                ScalarType::CheckedReference { .. }
            ),
        };
        let pointer_type = if let ScalarPlace::Dereference { pointer, .. } = root {
            if prepared {
                self.prepared_read_pointer_type(canonical_root.as_ref().unwrap(), pointer)?
            } else if let ScalarExpression::Name { name, .. } = pointer.as_ref() {
                self.binding_types.get(&self.binding(name, span)?)
            } else {
                None
            }
        } else {
            None
        };
        let reads_checked_aggregate = matches!(pointer_type,
            Some(ScalarType::CheckedReference { inner, .. })
                if matches!(inner.as_ref(), ScalarType::Struct(_) | ScalarType::Array { .. }));
        if !reads_checked_value
            && !reads_checked_aggregate
            && matches!(root, ScalarPlace::Dereference { pointer, .. } if !matches!(pointer.as_ref(), ScalarExpression::Name { .. }))
        {
            self.read_place_expressions(place, scope, source)?;
            self.point(
                CfgPointKind::Evaluate(expression.clone()),
                span,
                scope,
                BTreeSet::new(),
            );
            return Ok(ReferenceValue::Other);
        }
        if let (CheckedReadSource::Place(ordinal), Some(binding)) = (source, root_binding) {
            self.place_expressions_with_binding(place, scope, ordinal, Some(binding))?;
        } else {
            self.read_place_expressions(place, scope, source)?;
        }
        let pointer_point = match canonical_root {
            None => None,
            Some(root) => match root.place {
                ScalarPlace::Contextual { .. } => None,
                ScalarPlace::Dereference { span, .. } => {
                    Some(*self.dereference_points.get(&root.ordinal).ok_or_else(|| {
                        self.missing_context(
                            *span,
                            ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                        )
                    })?)
                }
                ScalarPlace::Name { .. } => None,
                ScalarPlace::Field { .. } | ScalarPlace::Index { .. } => unreachable!(),
            },
        };
        let candidates = match (source, root_binding) {
            (CheckedReadSource::PreparedMember { binding, .. }, _) | (_, Some(binding)) => {
                vec![self.reference_place(place, binding.clone(), None)]
            }
            _ if pointer_point.is_none() => vec![self.assignment_place(place, span)?],
            _ => Vec::new(),
        };
        let event = CfgPointKind::ReadPlace {
            place: place.clone(),
            pointer_point,
            candidates,
            reads_origin: reads_checked_value,
        };
        if reads_checked_value || reads_checked_aggregate {
            self.uncomputed_point(event, span, scope);
            Ok(ReferenceValue::Uncomputed)
        } else {
            self.point(event, span, scope, BTreeSet::new());
            Ok(ReferenceValue::Other)
        }
    }

    fn prepared_read_root(
        &self,
        root: &ReferencePlaceRoot<'_>,
    ) -> Result<Option<PreparedPlaceRoot<'a>>, ReferenceAnalysisError> {
        let ScalarPlace::Name { span, .. } = root.place else {
            return Ok(None);
        };
        self.prepared_place_root(root.ordinal, *span)
    }

    fn prepared_place_root(
        &self,
        ordinal: OccurrenceOrdinal,
        span: ByteSpan,
    ) -> Result<Option<PreparedPlaceRoot<'a>>, ReferenceAnalysisError> {
        let NamedPlaceRootFacts::Prepared(roots) = &self.call_sites.named_place_roots else {
            return Ok(None);
        };
        let identity = match roots.get(&ordinal) {
            Some(NamedPlaceRootIdentity::Lexical(binding)) => PreparedPlaceRoot::Lexical(binding),
            Some(NamedPlaceRootIdentity::ModuleValue(_)) => PreparedPlaceRoot::NonLexical,
            None if self
                .call_sites
                .structure
                .resolved_namespace_places
                .contains_key(&ordinal) =>
            {
                PreparedPlaceRoot::NonLexical
            }
            None => {
                return Err(self
                    .missing_context(span, ReferenceAnalysisErrorReason::MissingResolvedBinding))
            }
        };
        Ok(Some(identity))
    }

    fn prepared_read_place_type(
        &self,
        ordinal: OccurrenceOrdinal,
        place: &ScalarPlace,
    ) -> Result<&'a ScalarType, ReferenceAnalysisError> {
        self.call_sites
            .structure
            .checked_types
            .places
            .get(&ordinal)
            .ok_or_else(|| {
                self.missing_context(
                    scalar_place_target_span(place),
                    ReferenceAnalysisErrorReason::MissingCheckedPlaceType { ordinal: ordinal.0 },
                )
            })
    }

    fn prepared_read_pointer_type(
        &self,
        root: &ReferencePlaceRoot<'_>,
        pointer: &ScalarExpression,
    ) -> Result<Option<&'a ScalarType>, ReferenceAnalysisError> {
        let ScalarExpression::Name { name, span } = pointer else {
            // Preserve the inherited non-name dereference gate (direct core.pointer_cast).
            self.raw_indexed_move_type(root.place)?;
            return Ok(None);
        };
        let ordinal = self.expression_ordinal(
            OccurrenceParent::Place(root.ordinal),
            OccurrenceEdge::DereferencePointer,
        );
        if !matches!(
            self.prepared_name_identity(ordinal, *span)?,
            Some(PlainNameIdentity::Lexical(_))
        ) {
            return Err(ReferenceAnalysisError::MissingBinding {
                source_span: SourceSpan::new(
                    self.source.clone(),
                    scalar_place_target_span(root.place),
                ),
                name: name.clone(),
            });
        }
        self.call_sites
            .structure
            .checked_types
            .expressions
            .get(&ordinal)
            .map(Some)
            .ok_or_else(|| {
                self.missing_context(
                    *span,
                    ReferenceAnalysisErrorReason::MissingCheckedExpressionResult {
                        ordinal: ordinal.0,
                    },
                )
            })
    }

    fn place_indices(
        &mut self,
        place: &ScalarPlace,
        scope: ReferenceScopeId,
        ordinal: OccurrenceOrdinal,
    ) -> Result<(), ReferenceAnalysisError> {
        let parent = OccurrenceParent::Place(ordinal);
        match place {
            ScalarPlace::Contextual { .. } => {},
            ScalarPlace::Name { .. } | ScalarPlace::Dereference { .. } => {}
            ScalarPlace::Field { base, .. } => self.place_indices(
                base,
                scope,
                self.place_ordinal(parent, OccurrenceEdge::PlaceBase),
            )?,
            ScalarPlace::Index { base, index, .. } => {
                self.place_indices(
                    base,
                    scope,
                    self.place_ordinal(parent, OccurrenceEdge::PlaceBase),
                )?;
                self.expression_child(index, scope, parent, OccurrenceEdge::PlaceIndex)?;
            }
        }
        Ok(())
    }

    fn raw_indexed_move_type(
        &self,
        place: &ScalarPlace,
    ) -> Result<ScalarType, ReferenceAnalysisError> {
        match place {
            ScalarPlace::Contextual { ty, .. } => Ok(ty.clone()),
            ScalarPlace::Name { name, span } => {
                let binding = self.binding(name, *span)?;
                self.binding_types.get(&binding).cloned().ok_or_else(|| {
                    self.missing_context(
                        *span,
                        ReferenceAnalysisErrorReason::MissingResolvedBinding,
                    )
                })
            }
            ScalarPlace::Field { base, field, span } => {
                let ScalarType::Struct(id) = self.raw_indexed_move_type(base)? else {
                    return Err(self.missing_context(
                        *span,
                        ReferenceAnalysisErrorReason::MissingResolvedBinding,
                    ));
                };
                let ScalarFieldReference::Resolved(field) = field else {
                    return Err(self.missing_context(
                        *span,
                        ReferenceAnalysisErrorReason::MissingResolvedBinding,
                    ));
                };
                self.structs
                    .iter()
                    .find(|structure| structure.id == id)
                    .and_then(|structure| {
                        structure
                            .fields
                            .iter()
                            .find(|candidate| candidate.id == *field)
                    })
                    .map(|field| field.ty.clone())
                    .ok_or_else(|| {
                        self.missing_context(
                            *span,
                            ReferenceAnalysisErrorReason::MissingResolvedBinding,
                        )
                    })
            }
            ScalarPlace::Index { base, span, .. } => match self.raw_indexed_move_type(base)? {
                ScalarType::Array { element, .. } | ScalarType::RuntimeArray { element, .. } => {
                    Ok(*element)
                }
                _ => Err(self
                    .missing_context(*span, ReferenceAnalysisErrorReason::MissingResolvedBinding)),
            },
            ScalarPlace::Dereference { pointer, span } => {
                let pointer_type = match pointer.as_ref() {
                    ScalarExpression::Name { name, .. } => {
                        self.raw_indexed_move_type(&ScalarPlace::Name {
                            name: name.clone(),
                            span: *span,
                        })?
                    }
                    ScalarExpression::Call {
                        receiver: Some(receiver),
                        name,
                        type_arguments,
                        ..
                    } if receiver == "core"
                        && name == "pointer_cast"
                        && type_arguments.len() == 1 =>
                    {
                        type_arguments[0].ty.clone()
                    }
                    _ => {
                        return Err(self.missing_context(
                            *span,
                            ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                        ));
                    }
                };
                match pointer_type {
                    ScalarType::CheckedReference { inner, .. } => Ok(*inner),
                    ScalarType::RawPointer(inner) => Ok(*inner),
                    _ => Err(self.missing_context(
                        *span,
                        ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                    )),
                }
            }
        }
    }

    fn move_value(
        &mut self,
        value: &ScalarExpression,
        scope: ReferenceScopeId,
        ordinal: OccurrenceOrdinal,
    ) -> Result<(), ReferenceAnalysisError> {
        let (binding, place, ty, span) = match value {
            ScalarExpression::Name { name, span } => {
                let binding = match self.prepared_name_identity(ordinal, *span)? {
                    Some(PlainNameIdentity::Lexical(binding)) => Some(binding),
                    Some(PlainNameIdentity::Null | PlainNameIdentity::ModuleValue(_)) => None,
                    None => self.names.get(name),
                };
                let Some(binding) = binding else {
                    return Ok(());
                };
                (
                    binding,
                    ScalarPlace::Name {
                        name: name.clone(),
                        span: *span,
                    },
                    self.binding_types.get(binding).cloned().ok_or_else(|| {
                        self.missing_context(
                            *span,
                            ReferenceAnalysisErrorReason::MissingResolvedBinding,
                        )
                    })?,
                    *span,
                )
            }
            ScalarExpression::Member {
                receiver,
                name,
                receiver_span,
                span,
                ..
            } => {
                let (binding, field, ty) = match self.prepared_member_identity(ordinal, *span)? {
                    Some(PreparedMemberIdentity::Lexical { binding, field }) => {
                        if !self.binding_types.contains_key(binding) {
                            return Err(self.missing_context(
                                *span,
                                ReferenceAnalysisErrorReason::MissingResolvedBinding,
                            ));
                        }
                        (binding, field, self.checked_member_type(ordinal, *span)?)
                    }
                    Some(PreparedMemberIdentity::ModuleDirect { .. } | PreparedMemberIdentity::Other) => return Ok(()),
                    None => {
                        let Some(binding) = self.names.get(receiver) else {
                            return Ok(());
                        };
                        let Some(receiver_type) = self.binding_types.get(binding) else {
                            return Err(self.missing_context(
                                *span,
                                ReferenceAnalysisErrorReason::MissingResolvedBinding,
                            ));
                        };
                        let ScalarType::Struct(id) = receiver_type else {
                            return Ok(());
                        };
                        let field = self.raw_member_field(id, name, *span)?;
                        (binding, &field.id, &field.ty)
                    }
                };
                (
                    binding,
                    synthetic_member_place(receiver, *receiver_span, field, *span),
                    ty.clone(),
                    *span,
                )
            }
            ScalarExpression::IndexedRead { place, span } => {
                let ty = if matches!(
                    self.call_sites.named_place_roots,
                    NamedPlaceRootFacts::Prepared(_)
                ) {
                    let ordinal = self.place_ordinal(
                        OccurrenceParent::Expression(ordinal),
                        OccurrenceEdge::ExpressionPlace,
                    );
                    let root = self.place_root(place, ordinal);
                    if matches!(
                        self.prepared_read_root(&root)?,
                        Some(PreparedPlaceRoot::NonLexical)
                    ) {
                        return Ok(());
                    }
                    if let ScalarPlace::Dereference { pointer, .. } = root.place {
                        self.prepared_read_pointer_type(&root, pointer)?;
                    }
                    self.prepared_read_place_type(ordinal, place)?.clone()
                } else {
                    if matches!(reference_root(place), ScalarPlace::Name { name, .. }
                        if self.module_names.contains(name) && !self.names.contains_key(name))
                    {
                        return Ok(());
                    }
                    self.raw_indexed_move_type(place)?
                };
                let policy = copy_policy(&ty, self.structs, self.enums, &self.generic_parameters)
                    .map_err(|_| {
                    self.missing_context(
                        *span,
                        ReferenceAnalysisErrorReason::MissingResolvedBinding,
                    )
                })?;
                match policy {
                    CopyPolicy::Copy => return Ok(()),
                    CopyPolicy::Move => {
                        return Err(self.missing_context(
                            *span,
                            ReferenceAnalysisErrorReason::MoveFromArrayElement,
                        ));
                    }
                    CopyPolicy::Deferred => {
                        self.point(
                            CfgPointKind::DeferredArrayElement {
                                place: place.clone(),
                                ty,
                            },
                            *span,
                            scope,
                            BTreeSet::new(),
                        );
                        return Ok(());
                    }
                }
            }
            ScalarExpression::Dereference { place, span } => {
                let place_ordinal = self.place_ordinal(
                    OccurrenceParent::Expression(ordinal),
                    OccurrenceEdge::ExpressionPlace,
                );
                let root = self.place_root(place, place_ordinal);
                let ScalarPlace::Dereference { pointer, .. } = root.place else {
                    return Err(self.missing_context(
                        *span,
                        ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                    ));
                };
                let prepared = matches!(
                    self.call_sites.named_place_roots,
                    NamedPlaceRootFacts::Prepared(_)
                );
                let (ty, prepared_pointer_type) = if prepared {
                    (
                        self.prepared_read_place_type(place_ordinal, place)?.clone(),
                        self.prepared_read_pointer_type(&root, pointer)?,
                    )
                } else {
                    (self.raw_indexed_move_type(place)?, None)
                };
                let policy = copy_policy(&ty, self.structs, self.enums, &self.generic_parameters)
                    .map_err(|_| {
                    self.missing_context(
                        *span,
                        ReferenceAnalysisErrorReason::MissingResolvedBinding,
                    )
                })?;
                if policy == CopyPolicy::Copy {
                    return Ok(());
                }
                let pointer_type = if prepared {
                    prepared_pointer_type
                } else if let ScalarExpression::Name { name, .. } = pointer.as_ref() {
                    let binding = self.binding(name, *span)?;
                    self.binding_types.get(&binding)
                } else {
                    None
                };
                if !matches!(
                    pointer_type,
                    Some(ScalarType::CheckedReference {
                        mutability: ScalarReferenceMutability::Mutable,
                        ..
                    })
                ) {
                    return Err(self.missing_context(
                        *span,
                        ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                    ));
                }
                let pointer_point =
                    *self.dereference_points.get(&root.ordinal).ok_or_else(|| {
                        self.missing_context(
                            *span,
                            ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                        )
                    })?;
                self.point(
                    if policy == CopyPolicy::Deferred {
                        CfgPointKind::DeferredMoveThrough {
                            place: place.clone(),
                            ty,
                            pointer_point,
                            candidates: Vec::new(),
                        }
                    } else {
                        CfgPointKind::MoveThrough {
                            place: place.clone(),
                            ty,
                            pointer_point,
                            candidates: Vec::new(),
                        }
                    },
                    *span,
                    scope,
                    BTreeSet::new(),
                );
                return Ok(());
            }
            _ => return Ok(()),
        };
        let policy =
            copy_policy(&ty, self.structs, self.enums, &self.generic_parameters).map_err(|_| {
                self.missing_context(span, ReferenceAnalysisErrorReason::MissingResolvedBinding)
            })?;
        if policy == CopyPolicy::Copy {
            return Ok(());
        }
        let binding = binding.clone();
        let place = self.reference_place(&place, binding.clone(), None);
        self.point(
            if policy == CopyPolicy::Deferred {
                CfgPointKind::DeferredMove {
                    place,
                    ty,
                    owner: binding,
                }
            } else {
                CfgPointKind::Move {
                    place,
                    ty,
                    owner: binding,
                }
            },
            span,
            scope,
            BTreeSet::new(),
        );
        Ok(())
    }

    fn project_call_output(&mut self, producer: CfgPointId, output: usize) -> CfgPointId {
        let point = &self.cfg.points[producer.0];
        let CfgPointKind::Call {
            expression,
            output: 0,
            target,
            argument_points,
        } = &point.kind
        else {
            unreachable!("evaluated output-zero call")
        };
        let kind = CfgPointKind::Call {
            expression: expression.clone(),
            output,
            target: target.clone(),
            argument_points: argument_points.clone(),
        };
        let projection = self.point_with_origins(kind, point.source_span.range, point.scope, None);
        if self.aggregate_facts.neutral_array_calls.contains(&producer) {
            self.aggregate_facts.neutral_array_projections.insert(projection, producer);
        }
        projection
    }

    fn additional_receivers(
        &mut self,
        binding: &ScalarBinding,
        block: &ScalarBlock,
        scope: ReferenceScopeId,
        declared: &mut Vec<(String, ReferenceBindingId, Option<ReferenceBindingId>)>,
        call_producer: Option<CfgPointId>,
        receivers: &[BindingReceiverSlot],
        secondary: &[BindingOutput],
        position: BlockPosition,
    ) -> Result<(), ReferenceAnalysisError> {
        for receiver in &receivers[1..] {
            let before = self.cursor;
            match &secondary[receiver.position - 1] {
                BindingOutput::Evaluate {
                    position: source,
                    expression,
                } => {
                    self.expression(&binding.output_values[*source].value, scope, *expression)?;
                }
                BindingOutput::ProjectPrimary { output } => {
                    if let Some(producer) = call_producer {
                        self.project_call_output(producer, *output);
                    }
                }
            }
            let initializer = self.cursor.filter(|_| self.cursor != before);
            let id = ReferenceBindingId {
                source: self.source.clone(),
                function_span: self.function_span,
                declaration_span: receiver.span,
                block_span: block.span,
                kind: ReferenceBindingKind::Declared,
            };
            let previous = self.names.insert(receiver.name.clone(), id.clone());
            self.binding_types.insert(id.clone(), receiver.ty.clone());
            declared.push((receiver.name.clone(), id.clone(), previous));
            if matches!(receiver.ty, ScalarType::CheckedReference { .. }) {
                self.checked.insert(id.clone());
                self.uncomputed_point(CfgPointKind::Bind { binding: id }, receiver.span, scope);
            } else {
                self.point(
                    CfgPointKind::Bind { binding: id },
                    receiver.span,
                    scope,
                    BTreeSet::new(),
                );
            }
            self.record_binding_definition(position, receiver.position, false, initializer);
        }
        Ok(())
    }


    fn checked_backing_forward(&self, region: &BlockRegion, output_points: &[CfgPointId])
        -> Option<(OccurrenceOrdinal, CfgPointId)>
    {
        let calls = self.call_sites;
        let [first, result, status] = region.items.as_slice() else { return None };
        let (BlockItemKind::Binding(binding), BlockItemKind::FinalOutput(left), BlockItemKind::FinalOutput(right)) =
            (&first.kind, &result.kind, &status.kind) else { return None };
        let BindingInitialization::Outputs(outputs) = &binding.initialization else { return None };
        if !matches!(outputs.secondary.as_slice(), [BindingOutput::ProjectPrimary { output: 1 }])
            || !matches!(binding.receivers(), [left, right]
                if matches!(left.ty, ScalarType::CheckedReference { .. }) && aggregate::ordinary_value(&right.ty))
            || !matches!((left.output, right.output), (0, 1))
            || calls.boundary.root_outputs.len() != 2
            || !calls.boundary.parameters.iter().all(|parameter| aggregate::ordinary_value(&parameter.ty))
            || !calls.structure.module_storage_uses.is_empty()
            || !matches!(calls.call_occurrences.as_slice(), [occurrence] if occurrence.ordinal == outputs.primary)
            || !calls.allocation_length_call_targets.is_empty()
            || !calls.callable_escapes.is_empty()
        {
            return None;
        }
        let [read_left, read_right] = output_points else { return None };
        let bound = |lane, read: CfgPointId| {
            let BindingDefinition::Initialized { bind, value } =
                *self.proof_points.definitions.get(&(calls.structure.root, first.position, lane))?
                else { return None };
            let CfgPointKind::Bind { binding } = &self.cfg.points.get(bind.0)?.kind else { return None };
            matches!(&self.cfg.points.get(read.0)?.kind, CfgPointKind::Read { binding: actual } if actual == binding)
                .then_some(value)
        };
        let primary = bound(0, *read_left)?;
        let secondary = bound(1, *read_right)?;
        if self.proof_points.evaluations.get(&outputs.primary) != Some(&primary) {
            return None;
        }
        let CfgPointKind::Call { output: 0, target: primary_target @ ResolvedCallTarget::ModuleCallable {
            concrete: ConcreteCallSelection::Declaration, ..
        }, argument_points, .. } = &self.cfg.points.get(primary.0)?.kind else { return None };
        if !matches!(&self.cfg.points.get(secondary.0)?.kind, CfgPointKind::Call { output: 1, target, argument_points: args, .. }
            if target == primary_target && args == argument_points)
            || argument_points.len() != calls.boundary.parameters.len()
            || !argument_points.iter().enumerate().all(|(slot, point)| matches!(&self.cfg.points[point.0].kind,
                CfgPointKind::Read { binding } if self.proof_points.formals.get(&slot) == Some(binding)))
        {
            return None;
        }
        Some((outputs.primary, primary))
    }

    fn record_binding_definition(
        &mut self,
        position: BlockPosition,
        receiver: usize,
        allocation: bool,
        initializer: Option<CfgPointId>,
    ) {
        let bind = self.cursor.expect("existing binding definition point");
        if let CfgPointKind::Bind { binding } = &self.cfg.points[bind.0].kind {
            if let Some(ty) = self.binding_types.get(binding) {
                if self.independent_checked_query && !allocation && initializer.is_some() && aggregate::ordinary_value(ty) {
                    self.checked_scalar_storage.insert(binding.clone());
                }
                if (self.aggregate_facts.array_formal.is_some()
                    || self.aggregate_facts.local_array_copy_allocation.is_some())
                    && aggregate::array_neutral_scalar(ty)
                {
                    self.aggregate_facts.neutral_array_scalars.insert(binding.clone());
                }
                self.aggregate_facts.observe_binding(
                    &self.cfg,
                    bind,
                    initializer,
                    allocation,
                    ty,
                    position,
                );
            }
        }
        if self.capture_call_points {
            let definition = if allocation {
                BindingDefinition::Allocation { bind }
            } else if let Some(value) = initializer {
                BindingDefinition::Initialized { bind, value }
            } else {
                return;
            };
            self.proof_points
                .definitions
                .insert((position.block, position.item, receiver), definition);
        }
    }

    fn record_frozen_install(&mut self, destination: OccurrenceOrdinal, rhs: CfgPointId) {
        if self.capture_call_points {
            let install = self.cursor.expect("existing assignment install point");
            self.proof_points
                .installs
                .insert(destination, FrozenInstall { rhs, install });
        }
    }

    fn assignment_destination(
        &mut self,
        target: &ScalarAssignmentTarget,
        scope: ReferenceScopeId,
        ordinal: OccurrenceOrdinal,
    ) -> Result<ReferenceAssignmentDestination<'a>, ReferenceAnalysisError> {
        if let ScalarPlace::Contextual { binding, span, .. } = &target.place {
            if let DirectDestinationFacts::Prepared(rows) = &self.call_sites.direct_destinations {
                if let Some(identity @ DirectDestinationIdentity::Existing(id)) = rows.get(&ordinal) {
                    if id == binding && self.binding_types.contains_key(binding) {
                        return Ok(ReferenceAssignmentDestination::PreparedName(identity));
                    }
                }
            }
            return Err(self.missing_context(*span, ReferenceAnalysisErrorReason::MissingResolvedBinding));
        }
        if let ScalarPlace::Name { span, .. } = &target.place {
            return match &self.call_sites.direct_destinations {
                DirectDestinationFacts::Raw => Ok(ReferenceAssignmentDestination::RawName),
                DirectDestinationFacts::Prepared(rows) => rows
                    .get(&ordinal)
                    .map(ReferenceAssignmentDestination::PreparedName)
                    .ok_or_else(|| {
                        self.missing_context(
                            *span,
                            ReferenceAnalysisErrorReason::MissingResolvedBinding,
                        )
                    }),
            };
        }
        let root = self.place_root(&target.place, ordinal);
        if let ScalarPlace::Name { name, span } = root.place {
            let missing_root = || {
                self.missing_context(*span, ReferenceAnalysisErrorReason::MissingResolvedBinding)
            };
            let binding = match &self.call_sites.named_place_roots {
                NamedPlaceRootFacts::Prepared(roots) => match roots.get(&root.ordinal) {
                    Some(NamedPlaceRootIdentity::Lexical(binding)) => Some(binding.clone()),
                    Some(NamedPlaceRootIdentity::ModuleValue(_)) => None,
                    None if self
                        .call_sites
                        .structure
                        .resolved_namespace_places
                        .contains_key(&root.ordinal) =>
                    {
                        None
                    }
                    None => return Err(missing_root()),
                },
                NamedPlaceRootFacts::Raw => match self.names.get(name) {
                    Some(binding) => Some(binding.clone()),
                    None if self.module_names.contains(name) => None,
                    None => return Err(missing_root()),
                },
            };
            if let Some(binding) = binding {
                self.place_expressions_with_binding(&target.place, scope, ordinal, Some(&binding))?;
                return Ok(ReferenceAssignmentDestination::Resolved(
                    self.reference_place(&target.place, binding, None),
                ));
            }
            self.point(
                CfgPointKind::Evaluate(ScalarExpression::Name {
                    name: name.clone(),
                    span: *span,
                }),
                target.target_span,
                scope,
                BTreeSet::new(),
            );
            return Ok(ReferenceAssignmentDestination::EvaluationOnly);
        }
        self.place_expressions(&target.place, scope, ordinal)?;
        let pointer_point = *self.dereference_points.get(&root.ordinal).ok_or_else(|| {
            self.missing_context(
                target.target_span,
                ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
            )
        })?;
        Ok(ReferenceAssignmentDestination::Through(pointer_point))
    }

    fn block(
        &mut self,
        block: &ScalarBlock,
        ordinal: BlockOrdinal,
    ) -> Result<Option<ReferenceValue>, ReferenceAnalysisError> {
        Ok(self.block_result(block, ordinal, false)?.scalar)
    }

    fn block_result(
        &mut self,
        block: &ScalarBlock,
        ordinal: BlockOrdinal,
        projected_origins: bool,
    ) -> Result<ReferenceBlockResult, ReferenceAnalysisError> {
        let scope = ReferenceScopeId(self.next_scope);
        self.next_scope += 1;
        let calls = self.call_sites;
        let region = &calls.structure.blocks[ordinal.0];
        assert_eq!(
            region.items.len(),
            block.items.len(),
            "mismatched block item count in {:?}",
            self.source
        );
        self.point(
            CfgPointKind::ScopeEnter,
            region.span,
            scope,
            BTreeSet::new(),
        );
        let mut declared = Vec::new();
        let mut declared_contextual = Vec::new();
        let mut result = ReferenceBlockResult::default();
        let mut next_item = 0;
        while next_item < region.items.len() {
            let record = &region.items[next_item];
            assert_eq!(
                record.position, next_item,
                "mismatched block item position in {:?}",
                self.source
            );
            let item_index = record.position;
            next_item = item_index + 1;
            let item = &block.items[item_index];
            match (item, &record.kind) {
                (
                    ScalarBlockItem::LocalBinding(binding),
                    BlockItemKind::Binding(binding_region),
                ) => {
                    let receiver = &binding_region.receivers()[0];
                    let outputs = match &binding_region.initialization {
                        BindingInitialization::Outputs(outputs) => outputs,
                        BindingInitialization::Allocation { .. } => {
                            &calls.query_allocation_outputs[&(ordinal, item_index)]
                        }
                    };
                    let primary = &binding.value;
                    let primary_ordinal = outputs.primary;
                    let position = BlockPosition {
                        block: ordinal,
                        item: item_index,
                    };
                    let (raw_null, prepared_raw_null) = match primary {
                        ScalarExpression::Name { name, span }
                            if matches!(receiver.ty, ScalarType::RawPointer(_)) =>
                        {
                            match self.prepared_name_identity(primary_ordinal, *span)? {
                                Some(PlainNameIdentity::Null) => (true, true),
                                Some(_) => (false, false),
                                None => (name == "null", false),
                            }
                        }
                        _ => (false, false),
                    };
                    let before = self.cursor;
                    let value = if raw_null {
                        self.point(
                            CfgPointKind::Evaluate(primary.clone()),
                            expression_span(primary),
                            scope,
                            BTreeSet::new(),
                        );
                        ReferenceValue::Other
                    } else {
                        self.expression(primary, scope, primary_ordinal)?
                    };
                    let call_producer = if binding.output_origin
                        == ScalarBindingOutputOrigin::SingleExpression
                        && matches!(primary, ScalarExpression::Call { .. })
                    {
                        Some(self.cursor.expect("evaluated binding call"))
                    } else {
                        None
                    };
                    let initializer = self.cursor.filter(|_| self.cursor != before);
                    if prepared_raw_null
                        && (self.aggregate_facts.local_array_copy_allocation.is_some()
                            || (scope == ReferenceScopeId(0) && calls.call_occurrences.len() == 2
                                && matches!(self.proof_points.backing_descriptor_install,
                                    ScalarDescriptorCandidates::One(..))))
                    {
                        self.aggregate_facts.checked_raw_null_initializers.insert(
                            initializer.expect("prepared raw null evaluation"),
                        );
                    }
                    if self.capture_call_points && raw_null {
                        self.proof_points
                            .evaluations
                            .insert(primary_ordinal, initializer.expect("raw null evaluation"));
                    }
                    self.move_value(primary, scope, primary_ordinal)?;
                    if let Some(id) = &receiver.contextual_storage {
                        self.binding_types.insert(id.clone(), receiver.ty.clone());
                        self.point(CfgPointKind::Bind { binding: id.clone() }, receiver.span, scope, BTreeSet::new());
                        self.record_binding_definition(position, 0, false, initializer);
                        declared_contextual.push(id);
                        continue;
                    }
                    let id = ReferenceBindingId {
                        source: self.source.clone(),
                        function_span: self.function_span,
                        declaration_span: receiver.span,
                        block_span: block.span,
                        kind: ReferenceBindingKind::Declared,
                    };
                    self.binding_types.insert(id.clone(), receiver.ty.clone());
                    if binding.is_allocation {
                        self.cfg.allocations.insert(id.clone());
                    }
                    let origins = match value {
                        ReferenceValue::Checked(origins) => Some(origins),
                        ReferenceValue::Other
                            if matches!(receiver.ty, ScalarType::CheckedReference { .. }) =>
                        {
                            return Err(self.missing_origin(
                                receiver.span,
                                id,
                                ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                            ));
                        }
                        ReferenceValue::Other => None,
                        ReferenceValue::Uncomputed
                            if matches!(receiver.ty, ScalarType::CheckedReference { .. }) =>
                        {
                            self.checked.insert(id.clone());
                            self.origins.remove(&id);
                            self.uncomputed_point(
                                CfgPointKind::Bind {
                                    binding: id.clone(),
                                },
                                receiver.span,
                                scope,
                            );
                            self.record_binding_definition(
                                position,
                                0,
                                binding.is_allocation,
                                initializer,
                            );
                            let old = self.names.insert(receiver.name.clone(), id.clone());
                            declared.push((receiver.name.clone(), id, old));
                            self.additional_receivers(
                                binding,
                                block,
                                scope,
                                &mut declared,
                                call_producer,
                                binding_region.receivers(),
                                &outputs.secondary,
                                position,
                            )?;
                            continue;
                        }
                        ReferenceValue::Uncomputed => None,
                    };
                    let old = self.names.insert(receiver.name.clone(), id.clone());
                    if let Some(origins) = origins {
                        self.checked.insert(id.clone());
                        self.origins.insert(id.clone(), origins.clone());
                        self.point(
                            CfgPointKind::Bind {
                                binding: id.clone(),
                            },
                            receiver.span,
                            scope,
                            origins,
                        );
                    } else {
                        self.point(
                            CfgPointKind::Bind {
                                binding: id.clone(),
                            },
                            receiver.span,
                            scope,
                            BTreeSet::new(),
                        );
                    }
                    self.record_binding_definition(position, 0, binding.is_allocation, initializer);
                    declared.push((receiver.name.clone(), id, old));
                    self.additional_receivers(
                        binding,
                        block,
                        scope,
                        &mut declared,
                        call_producer,
                        binding_region.receivers(),
                        &outputs.secondary,
                        position,
                    )?;
                }
                (
                    ScalarBlockItem::Expression(expression),
                    kind @ (BlockItemKind::Evaluation { .. } | BlockItemKind::FinalOutput(_)),
                ) => {
                    let ordinal = match kind {
                        BlockItemKind::Evaluation { expression } => *expression,
                        BlockItemKind::FinalOutput(slot) => {
                            if let Some(row) = calls
                                .structure
                                .conditional_output_projections
                                .get(&slot.expression)
                            {
                                result = self
                                    .projected_conditional(expression, scope, region, slot, row)?;
                                continue;
                            }
                            slot.expression
                        }
                        _ => unreachable!("expression item region"),
                    };
                    #[cfg(feature = "internal-checker")]
                    if matches!(kind, BlockItemKind::Evaluation { .. })
                        && calls.structure.checker_directives.get(&ordinal).is_some_and(|marker|
                            marker.operation == super::checker_directive::CheckerOperation::Require
                                && matches!(marker.predicate, Some(super::checker_flow::CheckerPredicate::Integer(_)))
                        )
                    {
                        // The canonical checker walker has deliberately not
                        // created a runtime target/operand here. Preserve the
                        // program point, not a reference event or policy action.
                        self.point(CfgPointKind::CheckerRequire, expression_span(expression), scope, BTreeSet::new());
                        continue;
                    }
                    let value = self.expression_with_projected_origins(
                        expression,
                        scope,
                        ordinal,
                        projected_origins && matches!(kind, BlockItemKind::FinalOutput(_)),
                    )?;
                    let value_point = self.cursor.expect("evaluated output expression");
                    self.move_value(expression, scope, ordinal)?;
                    if let BlockItemKind::FinalOutput(slot) = kind {
                        if scope == ReferenceScopeId(0) && slot.output == 0
                            && self.aggregate_facts.array_formal.is_some()
                        {
                            self.aggregate_facts.array_return_move = self.cursor.filter(|moved| *moved != value_point);
                        }
                        let ty = if scope == ReferenceScopeId(0) {
                            &calls.boundary.root_outputs[slot.output].ty
                        } else {
                            &block.final_output_values[slot.output].ty
                        };
                        result.output_points.push(value_point);
                        if matches!(value, ReferenceValue::Checked(_)) {
                            result.scalar = Some(value);
                        } else if matches!(value, ReferenceValue::Uncomputed)
                            && matches!(ty, ScalarType::CheckedReference { .. })
                        {
                            result.scalar = Some(value);
                        }
                    }
                }
                (
                    ScalarBlockItem::Assignment(assignment),
                    BlockItemKind::Assignment { group: key },
                ) => {
                    let calls = self.call_sites;
                    let group = &calls.assignments[&(key.block, key.item)];
                    let output_types = self.assignment_output_types(group)?;
                    let mut values = Vec::new();
                    for evaluation in group.rhs_evaluations() {
                        let value = &assignment.values[evaluation.position];
                        let result = self.expression(value, scope, evaluation.expression)?;
                        let rhs_point = self.cursor.expect("evaluated assignment output");
                        self.move_value(value, scope, evaluation.expression)?;
                        values.push((result, rhs_point));
                    }
                    for projection in group.projected_outputs() {
                        let producer = values[projection.producer.position].1;
                        let rhs_point = self.project_call_output(producer, projection.output);
                        values.push((ReferenceValue::Uncomputed, rhs_point));
                    }
                    let destinations = group
                        .destinations()
                        .zip(&values)
                        .map(|(slot, _)| {
                            self.assignment_destination(
                                &assignment.targets[slot.position],
                                scope,
                                slot.destination,
                            )
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    let capture = if group.previous_observations().len() > 1 {
                        Some(self.point(
                            CfgPointKind::CaptureAssignmentPrevious { writes: Vec::new() },
                            group.span,
                            scope,
                            BTreeSet::new(),
                        ))
                    } else {
                        None
                    };
                    let mut array_rebind = None;
                    let mut simple_destinations = assignment.values.len() == 1
                        && values.first().is_some_and(|(_, rhs)| self.aggregate_facts.array_calls.contains_key(rhs));
                    for ((slot, (value, rhs_point)), destination) in
                        group.installs().zip(values).zip(destinations)
                    {
                        simple_destinations &= matches!(&destination, ReferenceAssignmentDestination::PreparedName(DirectDestinationIdentity::Existing(_)));
                        let position = slot.position;
                        let target = &assignment.targets[position];
                        if matches!(&destination,
                                ReferenceAssignmentDestination::PreparedName(DirectDestinationIdentity::Module(_))
                                | ReferenceAssignmentDestination::EvaluationOnly
                                | ReferenceAssignmentDestination::RawName)
                        {
                            self.proof_points.has_nonlexical_install = true;
                            if self.aggregate_facts.local_array_copy_allocation.is_some() {
                                self.aggregate_facts.checked_producer_nonlocal_installs.insert(rhs_point);
                            }
                        }
                        if let ScalarPlace::Contextual { binding, span, .. } = &target.place {
                            let target = self.reference_place(&target.place, binding.clone(), None);
                            self.point(CfgPointKind::Assign {
                                target,
                                rhs_point,
                                previous_origins: BTreeSet::new(),
                                previous_loans: Vec::new(),
                            }, *span, scope, BTreeSet::new());
                            self.record_frozen_install(slot.destination, rhs_point);
                            continue;
                        }
                        if let ScalarPlace::Name { name, span } = &target.place {
                            let lexical = match destination {
                                ReferenceAssignmentDestination::PreparedName(identity) => {
                                    match identity {
                                        DirectDestinationIdentity::Existing(binding) => {
                                            Some((binding.clone(), None))
                                        }
                                        DirectDestinationIdentity::Introduce { binding, name } => {
                                            Some((binding.clone(), Some(name.as_str())))
                                        }
                                        DirectDestinationIdentity::Module(_) => None,
                                    }
                                }
                                ReferenceAssignmentDestination::RawName => {
                                    match self.names.get(name) {
                                        Some(binding) => Some((binding.clone(), None)),
                                        None if self.module_names.contains(name) => None,
                                        None => Some((
                                            ReferenceBindingId {
                                                source: self.source.clone(),
                                                function_span: self.function_span,
                                                declaration_span: target.target_span,
                                                block_span: block.span,
                                                kind: ReferenceBindingKind::Declared,
                                            },
                                            Some(name.as_str()),
                                        )),
                                    }
                                }
                                _ => unreachable!("staged direct assignment destination"),
                            };
                            let Some((id, introduction)) = lexical else {
                                if matches!(value, ReferenceValue::Checked(_)) {
                                    return Err(self.missing_context(
                                        *span,
                                        ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                                    ));
                                }
                                self.point(
                                    CfgPointKind::Evaluate(ScalarExpression::Name {
                                        name: name.clone(),
                                        span: *span,
                                    }),
                                    *span,
                                    scope,
                                    BTreeSet::new(),
                                );
                                self.record_frozen_install(slot.destination, rhs_point);
                                continue;
                            };
                            if let Some(name) = introduction {
                                self.names.insert(name.to_owned(), id.clone());
                                let ty = output_types.get(position).ok_or_else(|| {
                                    self.missing_context(
                                        target.target_span,
                                        ReferenceAnalysisErrorReason::MissingResolvedBinding,
                                    )
                                })?;
                                self.binding_types.insert(id.clone(), ty.clone());
                                declared.push((name.to_owned(), id.clone(), None));
                            }
                            let target_place =
                                self.reference_place(&target.place, id.clone(), None);
                            let previous_origins =
                                self.origins.get(&id).cloned().unwrap_or_default();
                            let previous_loans = previous_origins
                                .iter()
                                .filter_map(|origin| match &self.cfg.facts[origin.0] {
                                    ReferenceOrigin::Fresh { loan, .. }
                                    | ReferenceOrigin::BorrowedFrom { loan, .. } => {
                                        Some(loan.clone())
                                    }
                                    ReferenceOrigin::Null { .. }
                                    | ReferenceOrigin::Invalid { .. } => None,
                                })
                                .collect();
                            let assign = CfgPointKind::Assign {
                                target: target_place,
                                rhs_point,
                                previous_origins,
                                previous_loans,
                            };
                            if let ReferenceValue::Checked(origins) = value {
                                self.checked.insert(id.clone());
                                self.origins.insert(id.clone(), origins.clone());
                                self.point(assign, *span, scope, origins);
                            } else if matches!(value, ReferenceValue::Uncomputed)
                                && self.checked.contains(&id)
                            {
                                self.checked.insert(id.clone());
                                self.origins.remove(&id);
                                self.uncomputed_point(assign, *span, scope);
                            } else {
                                if self.checked.contains(&id) {
                                    return Err(self.missing_origin(
                                        *span,
                                        id,
                                        ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                                    ));
                                }
                                self.origins.remove(&id);
                                self.point(assign, *span, scope, BTreeSet::new());
                            }
                        } else {
                            if let ReferenceAssignmentDestination::Through(pointer_point) =
                                destination
                            {
                                let assign = CfgPointKind::AssignThrough {
                                    place: target.place.clone(),
                                    pointer_point,
                                    rhs_point,
                                    candidates: Vec::new(),
                                    previous_origins: BTreeSet::new(),
                                    previous_loans: Vec::new(),
                                };
                                match value {
                                    ReferenceValue::Checked(origins) => {
                                        self.point(assign, target.target_span, scope, origins);
                                    }
                                    ReferenceValue::Uncomputed
                                        if matches!(
                                            output_types[position],
                                            ScalarType::CheckedReference { .. }
                                        ) =>
                                    {
                                        self.uncomputed_point(assign, target.target_span, scope);
                                    }
                                    _ => {
                                        self.point(
                                            assign,
                                            target.target_span,
                                            scope,
                                            BTreeSet::new(),
                                        );
                                    }
                                }
                            } else {
                                let target_place = match destination {
                                    ReferenceAssignmentDestination::EvaluationOnly => continue,
                                    ReferenceAssignmentDestination::Resolved(place) => place,
                                    ReferenceAssignmentDestination::RawName
                                    | ReferenceAssignmentDestination::PreparedName(_)
                                    | ReferenceAssignmentDestination::Through(_) => {
                                        unreachable!("staged projected assignment destination")
                                    }
                                };
                                let assign = CfgPointKind::Assign {
                                    target: target_place,
                                    rhs_point,
                                    previous_origins: BTreeSet::new(),
                                    previous_loans: Vec::new(),
                                };
                                match value {
                                    ReferenceValue::Checked(origins) => {
                                        self.point(assign, target.target_span, scope, origins);
                                    }
                                    ReferenceValue::Uncomputed
                                        if matches!(
                                            output_types[position],
                                            ScalarType::CheckedReference { .. }
                                        ) =>
                                    {
                                        self.uncomputed_point(assign, target.target_span, scope);
                                    }
                                    _ => {
                                        self.point(
                                            assign,
                                            target.target_span,
                                            scope,
                                            BTreeSet::new(),
                                        );
                                    }
                                }
                            }
                        }
                        let install = self.cursor.expect("assignment install point");
                        if simple_destinations && position == 0 && self.aggregate_facts.array_calls.get(&rhs_point)
                            .is_some_and(|(_, _, binding)| matches!(&self.cfg.points[install.0].kind,
                                CfgPointKind::Assign { target, rhs_point: actual, .. }
                                    if *actual == rhs_point && target.projections.is_empty() && target.binding == *binding))
                        {
                            array_rebind = Some(install);
                        }
                        self.record_frozen_install(slot.destination, rhs_point);
                        if let Some(capture) = capture.filter(|_| {
                            self.capture_call_points && scope == ReferenceScopeId(0)
                                && assignment.values.len() == 1
                                && (!matches!(self.proof_points.scalar_descriptor_install, ScalarDescriptorCandidates::Multiple)
                                    || !matches!(self.proof_points.backing_descriptor_install, ScalarDescriptorCandidates::Multiple))
                                && matches!(&calls.named_place_roots, NamedPlaceRootFacts::Prepared(_))
                        }) {
                            if let (
                                ScalarType::CheckedReference { inner, .. },
                                CfgPointKind::Assign { target, .. },
                                CfgPointKind::Call { output, target: ResolvedCallTarget::ModuleCallable { .. }, .. },
                                Some(evaluation),
                            ) = (
                                &output_types[position],
                                &self.cfg.points[install.0].kind,
                                &self.cfg.points[rhs_point.0].kind,
                                group.rhs_evaluations().next(),
                            ) {
                                if let ScalarType::Struct(id) = inner.as_ref() {
                                    if target.projections.is_empty() && *output == position
                                        && calls.boundary.root_outputs.iter().all(|output| {
                                            aggregate::ordinary_value(&output.ty) || matches!(output.ty, ScalarType::Unit | ScalarType::Enum(_))
                                        })
                                    {
                                        let known = [&self.proof_points.scalar_descriptor_install, &self.proof_points.backing_descriptor_install]
                                            .into_iter().find_map(|candidate| match candidate {
                                                ScalarDescriptorCandidates::One(_, marker) if &marker.structure == id => Some(marker.validate_backing),
                                                _ => None,
                                            });
                                        let class = known.or_else(|| {
                                            let declaration = self.structs.iter().find(|declaration| &declaration.id == id)?;
                                            if declaration.fields.is_empty() {
                                                return None;
                                            }
                                            let mut fields = 0;
                                            let supported = declaration.fields.iter().all(|field| match &field.ty {
                                                ScalarType::RawPointer(_) => {
                                                    fields += 1;
                                                    fields == 1
                                                }
                                                ty => aggregate::ordinary_value(ty) || matches!(ty, ScalarType::Enum(_)),
                                            });
                                            (supported && (fields == 0 || *output == 0)).then_some(fields == 1)
                                        });
                                        if let Some(validate_backing) = class.filter(|class| !*class || *output == 0) {
                                            let candidate = if validate_backing {
                                                &mut self.proof_points.backing_descriptor_install
                                            } else {
                                                &mut self.proof_points.scalar_descriptor_install
                                            };
                                            match candidate {
                                                ScalarDescriptorCandidates::Multiple => {}
                                                ScalarDescriptorCandidates::One(previous, _) if *previous != slot.destination => {
                                                    *candidate = ScalarDescriptorCandidates::Multiple;
                                                }
                                                _ => {
                                                    let marker = ScalarDescriptorInstall {
                                                        validate_backing,
                                                        frozen: FrozenInstall { rhs: rhs_point, install },
                                                        capture,
                                                        binding: target.binding.clone(),
                                                        call: evaluation.expression,
                                                        output: *output,
                                                        structure: id.clone(),
                                                    };
                                                    if let ScalarDescriptorCandidates::One(_, previous) = candidate {
                                                        **previous = marker;
                                                    } else {
                                                        *candidate = ScalarDescriptorCandidates::One(slot.destination, Box::new(marker));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(capture) = capture {
                            let install = self.cursor.expect("assignment install point");
                            let CfgPointKind::CaptureAssignmentPrevious { writes } =
                                &mut self.cfg.points[capture.0].kind
                            else {
                                unreachable!("assignment group capture")
                            };
                            writes.push(install);
                        }
                    }
                    if let Some(install) = array_rebind.filter(|_| simple_destinations) {
                        self.aggregate_facts.array_installs.insert(install);
                    }
                    let continuation = group.continuation();
                    assert_eq!(
                        continuation,
                        BlockPosition {
                            block: ordinal,
                            item: item_index + 1
                        }
                    );
                    next_item = continuation.item;
                }
                _ => panic!(
                    "mismatched block item {ordinal:?}/{item_index} in {:?}",
                    self.source
                ),
            }
        }
        if scope == ReferenceScopeId(0) {
            let backing_forward = self.checked_backing_forward(region, &result.output_points);
            for (slot, &value_point) in region.final_outputs().zip(&result.output_points) {
                let metadata = &calls.boundary.root_outputs[slot.output];
                assert_eq!(metadata.output, slot.output);
                self.uncomputed_point(
                    CfgPointKind::ReturnOutput {
                        output: slot.output,
                        value_point,
                        checked: matches!(metadata.ty, ScalarType::CheckedReference { .. }),
                    },
                    slot.span,
                    scope,
                );
                if let Some((ordinal, primary)) = backing_forward.filter(|_| slot.output == 0) {
                    self.aggregate_result.checked_backing_forward_candidate =
                        Some((ordinal, primary, self.cursor.expect("checked backing terminal output")));
                }
            }
        }
        self.point(CfgPointKind::ScopeExit, region.span, scope, BTreeSet::new());
        if self.aggregate_facts.observes_values() {
            self.aggregate_facts.scope_exits.insert(self.cursor.expect("scope exit"), ordinal);
        }
        if scope == ReferenceScopeId(0) && region.final_outputs().next().is_some() {
            let return_span = ByteSpan::new(
                region.final_outputs().next().expect("output").span.start,
                region.final_outputs().last().expect("output").span.end,
            );
            if let Some(value) = &result.scalar {
                match value {
                    ReferenceValue::Checked(origins) => {
                        self.point(CfgPointKind::Return, return_span, scope, origins.clone());
                    }
                    ReferenceValue::Uncomputed => {
                        self.uncomputed_point(CfgPointKind::Return, return_span, scope);
                    }
                    ReferenceValue::Other => {
                        self.point(CfgPointKind::Return, return_span, scope, BTreeSet::new());
                    }
                }
            } else {
                self.point(CfgPointKind::Return, return_span, scope, BTreeSet::new());
            }
        }
        for id in declared_contextual {
            self.binding_types.remove(id);
        }
        for (name, id, previous) in declared.into_iter().rev() {
            self.origins.remove(&id);
            self.checked.remove(&id);
            self.binding_types.remove(&id);
            if let Some(previous) = previous {
                self.names.insert(name, previous);
            } else {
                self.names.remove(&name);
            }
        }
        Ok(result)
    }
}

#[derive(Clone, Default, PartialEq)]
struct ReferenceEdgeState {
    aggregate: Option<aggregate::AggregateEdgeState>,
    bindings: BTreeMap<ReferenceBindingId, BTreeSet<ReferenceOriginId>>,
    projected: Vec<ReferenceProjectedState>,
    uninitialized: HashSet<ReferenceBindingId>,
    value: Option<BTreeSet<ReferenceOriginId>>,
    released: BTreeSet<ReferenceBindingId>,
    invalidated: BTreeSet<ReferenceBindingId>,
    point_values: ReferencePointValues,
    return_outputs: BTreeMap<usize, BTreeSet<ReferenceOriginId>>,
    moved: Vec<(ReferencePlaceId, SourceSpan)>,
    assignment_previous: BTreeMap<CfgPointId, BTreeSet<ReferenceOriginId>>,
}

#[derive(Clone, Default, PartialEq)]
struct ReferencePointValues(Vec<(CfgPointId, BTreeSet<ReferenceOriginId>)>);

impl ReferencePointValues {
    fn position(&self, point: CfgPointId) -> Result<usize, usize> {
        self.0.binary_search_by_key(&point, |(index, _)| *index)
    }

    fn get(&self, point: CfgPointId) -> Option<&BTreeSet<ReferenceOriginId>> {
        self.position(point).ok().map(|index| &self.0[index].1)
    }

    fn record(
        &mut self,
        point: CfgPointId,
        origins: &Option<BTreeSet<ReferenceOriginId>>,
        last_use: &[usize],
    ) {
        self.0
            .retain(|(index, _)| index.0 > point.0 || last_use[index.0] > point.0);
        if last_use[point.0] > point.0 {
            match (self.position(point), origins) {
                (Ok(index), Some(origins)) => self.0[index].1 = origins.clone(),
                (Err(index), Some(origins)) => self.0.insert(index, (point, origins.clone())),
                (Ok(index), None) => {
                    self.0.remove(index);
                }
                (Err(_), None) => {}
            }
        }
    }

    fn clear_from(&mut self, point: CfgPointId) {
        let retained = self.0.partition_point(|(index, _)| *index < point);
        self.0.truncate(retained);
    }
}

#[cfg(test)]
#[test]
fn sparse_reference_point_values_keep_path_presence_and_expire_at_original_boundaries() {
    let uses = [4, 3, 2, 6, 4, 6, 6];
    let origins = BTreeSet::from([ReferenceOriginId(0)]);
    let empty = BTreeSet::new();
    let mut first = ReferencePointValues::default();
    first.record(CfgPointId(0), &Some(origins.clone()), &uses);
    first.record(CfgPointId(1), &Some(empty.clone()), &uses);
    first.record(CfgPointId(2), &Some(empty.clone()), &uses);
    assert_eq!(first.get(CfgPointId(0)), Some(&origins));
    assert_eq!(first.get(CfgPointId(1)), Some(&empty));
    assert_eq!(first.get(CfgPointId(2)), None);

    let mut sibling = first.clone();
    sibling.record(CfgPointId(3), &Some(origins.clone()), &uses);
    assert_eq!(first.get(CfgPointId(1)), Some(&empty));
    assert_eq!(sibling.get(CfgPointId(1)), None);
    sibling.record(CfgPointId(1), &Some(empty.clone()), &uses);
    assert_eq!(sibling.get(CfgPointId(3)), Some(&origins));
    assert_eq!(sibling.get(CfgPointId(1)), Some(&empty));
    sibling.clear_from(CfgPointId(3));
    assert_eq!(sibling.get(CfgPointId(3)), None);
    assert!(sibling == first);

    sibling.record(CfgPointId(1), &None, &uses);
    assert_eq!(sibling.get(CfgPointId(1)), None);
    sibling.record(CfgPointId(4), &None, &uses);
    assert_eq!(sibling.get(CfgPointId(0)), None);
}

#[derive(Clone, PartialEq)]
struct ReferenceProjectedState {
    place: ReferencePlaceId,
    origins: BTreeSet<ReferenceOriginId>,
    uninitialized: bool,
}

fn reference_places_same(left: &ReferencePlaceId, right: &ReferencePlaceId) -> bool {
    left.binding == right.binding
        && left.projections.len() == right.projections.len()
        && left
            .projections
            .iter()
            .zip(&right.projections)
            .all(|(left, right)| match (left, right) {
                (
                    ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(left)),
                    ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(right)),
                ) => left == right,
                (
                    ReferencePlaceProjection::Index(ScalarExpression::Integer {
                        value: left, ..
                    }),
                    ReferencePlaceProjection::Index(ScalarExpression::Integer {
                        value: right, ..
                    }),
                ) => left == right,
                (
                    ReferencePlaceProjection::Dereference(left),
                    ReferencePlaceProjection::Dereference(right),
                ) => left == right,
                _ => false,
            })
}

fn available_place(place: &ReferencePlaceId) -> ReferencePlaceId {
    let mut resolved = place.clone();
    let mut projections = Vec::new();
    for projection in &place.projections {
        match projection {
            ReferencePlaceProjection::Dereference(loan) => {
                let owner = available_place(&loan.origin_place);
                resolved.binding = owner.binding;
                projections = owner.projections;
            }
            projection => projections.push(projection.clone()),
        }
    }
    resolved.projections = projections;
    resolved
}

fn unavailable_place(state: &ReferenceEdgeState, place: &ReferencePlaceId) -> bool {
    let place = available_place(place);
    state
        .moved
        .iter()
        .any(|(moved, _)| reference_places_overlap(moved, &place))
}

fn unavailable_origins(state: &ReferenceEdgeState, place: &ReferencePlaceId) -> Vec<SourceSpan> {
    let place = available_place(place);
    state
        .moved
        .iter()
        .filter(|(moved, _)| reference_places_overlap(moved, &place))
        .map(|(_, origin)| origin.clone())
        .collect()
}

fn reference_read_reachable(
    points: &[ReferenceFlowPoint],
    from: CfgPointId,
    binding: &ReferenceBindingId,
) -> bool {
    let mut pending = points[from.0].successors.clone();
    let mut visited = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if !visited.insert(id.0) {
            continue;
        }
        if matches!(&points[id.0].kind, CfgPointKind::Read { binding: read } if read == binding) {
            return true;
        }
        if matches!(&points[id.0].kind, CfgPointKind::Assign { target, .. } if target.binding == *binding && target.projections.is_empty())
            || matches!(&points[id.0].kind, CfgPointKind::Bind { binding: bound } if bound == binding)
            || matches!(&points[id.0].kind, CfgPointKind::ScopeExit if points[id.0].source_span.range == binding.block_span)
        {
            continue;
        }
        pending.extend(&points[id.0].successors);
    }
    false
}

fn loan_borrows_place(loan: &ReferenceLoanId, place: &ReferencePlaceId) -> bool {
    reference_places_overlap(&available_place(&loan.origin_place), place)
        || loan
            .parent
            .as_ref()
            .is_some_and(|parent| loan_borrows_place(parent, place))
}

fn conflicting_live_loan(
    points: &[ReferenceFlowPoint],
    facts: &[ReferenceOrigin],
    state: &ReferenceEdgeState,
    point: CfgPointId,
    place: &ReferencePlaceId,
    consuming_origin: Option<ReferenceOriginId>,
) -> Vec<SourceSpan> {
    let place = available_place(place);
    let mut conflicts = Vec::new();
    for (binding, origins) in &state.bindings {
        let mut reachable = false;
        for origin in origins {
            if Some(*origin) == consuming_origin {
                continue;
            }
            let loan = match &facts[origin.0] {
                ReferenceOrigin::Fresh { loan, .. } | ReferenceOrigin::BorrowedFrom { loan, .. } => loan,
                _ => continue,
            };
            if !loan_borrows_place(loan, &place) {
                continue;
            }
            if !reachable {
                if !reference_read_reachable(points, point, binding) {
                    break;
                }
                reachable = true;
            }
            conflicts.push(SourceSpan::new(
                loan.origin_place.source.clone(),
                loan.creation_span,
            ));
        }
    }
    conflicts
}

fn write_projected_reference(
    state: &mut ReferenceEdgeState,
    place: &ReferencePlaceId,
    origins: &BTreeSet<ReferenceOriginId>,
) {
    state
        .projected
        .retain(|known| !reference_places_overlap(&known.place, place));
    state.projected.push(ReferenceProjectedState {
        place: place.clone(),
        origins: origins.clone(),
        uninitialized: false,
    });
}

fn assignment_pointer_candidates(
    place: &ScalarPlace,
    origins: &BTreeSet<ReferenceOriginId>,
    facts: &[ReferenceOrigin],
) -> Vec<InvalidationCandidate> {
    origins
        .iter()
        .filter_map(|origin| {
            let loan = match &facts[origin.0] {
                ReferenceOrigin::Fresh { loan, .. }
                | ReferenceOrigin::BorrowedFrom { loan, .. } => loan,
                ReferenceOrigin::Null { .. } | ReferenceOrigin::Invalid { .. } => return None,
            };
            let mut resolved_place = loan.origin_place.clone();
            resolved_place.place = place.clone();
            collect_reference_projections(place, None, &mut resolved_place.projections);
            Some(InvalidationCandidate {
                origin: *origin,
                place: resolved_place,
                loan: loan.clone(),
            })
        })
        .collect()
}

fn previous_place_origins(
    state: &ReferenceEdgeState,
    facts: &[ReferenceOrigin],
    target: &ReferencePlaceId,
) -> BTreeSet<ReferenceOriginId> {
    if target.projections.is_empty() {
        state
            .bindings
            .get(&target.binding)
            .cloned()
            .unwrap_or_default()
    } else {
        state
            .bindings
            .values()
            .flat_map(|origins| origins.iter().copied())
            .filter(|origin| match &facts[origin.0] {
                ReferenceOrigin::Fresh { loan, .. }
                | ReferenceOrigin::BorrowedFrom { loan, .. } => {
                    reference_places_overlap(&loan.origin_place, target)
                }
                ReferenceOrigin::Null { .. } | ReferenceOrigin::Invalid { .. } => false,
            })
            .collect()
    }
}

fn previous_candidate_origins(
    state: &ReferenceEdgeState,
    facts: &[ReferenceOrigin],
    candidates: &[InvalidationCandidate],
) -> BTreeSet<ReferenceOriginId> {
    state
        .bindings
        .values()
        .flat_map(|origins| origins.iter().copied())
        .filter(|origin| match &facts[origin.0] {
            ReferenceOrigin::Fresh { loan, .. } | ReferenceOrigin::BorrowedFrom { loan, .. } => {
                !candidates
                    .iter()
                    .any(|candidate| candidate.origin == *origin)
                    && candidates.iter().any(|candidate| {
                        reference_places_overlap(&loan.origin_place, &candidate.place)
                    })
            }
            ReferenceOrigin::Null { .. } | ReferenceOrigin::Invalid { .. } => false,
        })
        .collect()
}

fn previous_origin_loans(
    origins: &BTreeSet<ReferenceOriginId>,
    facts: &[ReferenceOrigin],
) -> Vec<ReferenceLoanId> {
    origins
        .iter()
        .filter_map(|origin| match &facts[origin.0] {
            ReferenceOrigin::Fresh { loan, .. } | ReferenceOrigin::BorrowedFrom { loan, .. } => {
                Some(loan.clone())
            }
            ReferenceOrigin::Null { .. } | ReferenceOrigin::Invalid { .. } => None,
        })
        .collect()
}

struct PassiveCheckedReader {
    binding: ReferenceBindingId,
    bind: CfgPointId,
    dereference: CfgPointId,
}

struct PassiveDescriptorRead {
    checked_reader: Option<PassiveCheckedReader>,
    projection: CfgPointId,
    scalar_projection: Option<CfgPointId>,
    literal: CfgPointId,
    call: CfgPointId,
    field: ScalarStructFieldId,
}

fn passive_descriptor_read(
    cfg: &ScalarReferenceCfg,
    marker: &ScalarDescriptorInstall,
    facts: &aggregate::AggregateFlowFacts,
    sites: &FunctionCallSites,
    proofs: &CallablePointFacts,
    structs: &[ScalarStruct],
) -> Option<PassiveDescriptorRead> {
    if sites.call_occurrences.len() != 2 || !sites.allocation_length_call_targets.is_empty()
        || facts.literals.len() != 1
    {
        return None;
    }
    let (&literal, members) = facts.literals.first_key_value()?;
    let [(member, alias_read)] = members.as_slice() else { return None };
    let field = sites.structure.literal_fields.get(member)?;
    if field.structure != marker.structure { return None }
    let CfgPointKind::Read { binding: alias } = &cfg.points.get(alias_read.0)?.kind else { return None };
    let binding_for_literal = |point: CfgPointId| match &cfg.points.get(point.0)?.kind {
        CfgPointKind::Bind { binding } => Some(binding),
        _ => None,
    };
    let mut carrier = None;
    let mut alias_start = None;
    for (&bind, &(rhs, _)) in &facts.installations {
        let binding = binding_for_literal(bind)?;
        if rhs == literal {
            if carrier.replace((binding, bind)).is_some() { return None }
        }
        if binding == alias {
            if !facts.checked_raw_null_initializers.contains(&rhs) || alias_start.replace(bind).is_some() { return None }
        }
    }
    let (carrier, carrier_start) = carrier?;
    let alias_start = alias_start?;
    if alias == carrier || carrier == &marker.binding || alias == &marker.binding
        || cfg.points[alias_start.0].scope != ReferenceScopeId(0)
        || cfg.points[carrier_start.0].scope != ReferenceScopeId(0)
    {
        return None;
    }
    let mut assignment = None;
    let mut call = None;
    let mut carrier_read = None;
    let mut carrier_move = None;
    let mut scalar_projection = None;
    for point in &cfg.points {
        if point.successors.iter().any(|next| next.0 <= point.id.0) { return None }
        match &point.kind {
            CfgPointKind::Assign { target, rhs_point, .. } if &target.binding == alias => {
                if !target.projections.is_empty() || assignment.replace((point.id, *rhs_point)).is_some() { return None }
            }
            CfgPointKind::Assign { target, .. } if &target.binding == carrier => return None,
            CfgPointKind::Read { binding } if binding == alias && point.id != *alias_read => return None,
            CfgPointKind::Read { binding } if binding == carrier => {
                if carrier_read.replace(point.id).is_some() { return None }
            }
            CfgPointKind::Move { place, owner, .. } if owner == carrier => {
                if &place.binding != carrier || !place.projections.is_empty()
                    || carrier_move.replace(point.id).is_some() { return None }
            }
            CfgPointKind::Borrow { place, .. } | CfgPointKind::DeferredMove { place, .. }
                if &place.binding == carrier || &place.binding == alias => return None,
            CfgPointKind::ReadPlace {
                place: ScalarPlace::Field { field: ScalarFieldReference::Resolved(scalar), .. },
                pointer_point: Some(pointer),
                reads_origin: false,
                ..
            } if scalar != field && scalar.structure == marker.structure
                && marker.frozen.install.0 < point.id.0
                && matches!(&cfg.points.get(pointer.0)?.kind,
                    CfgPointKind::Read { binding } if binding == &marker.binding) =>
            {
                let declared = structs.iter().find(|decl| decl.id == scalar.structure)?
                    .fields.iter().find(|decl| decl.id == *scalar)?;
                if !aggregate::ordinary_value(&declared.ty)
                    || scalar_projection.replace(point.id).is_some()
                {
                    return None;
                }
            }
            CfgPointKind::Call { output: 0, .. } if point.id == marker.frozen.rhs => {}
            CfgPointKind::Call { output: 0, target: ResolvedCallTarget::ModuleCallable { .. }, argument_points, .. } => {
                let [actual] = argument_points.as_slice() else { return None };
                if call.replace((point.id, *actual)).is_some() { return None }
            }
            CfgPointKind::Call { expression, target, .. } => {
                if !matches!(&cfg.points[marker.frozen.rhs.0].kind,
                    CfgPointKind::Call { expression: producer, target: source, .. }
                    if expression == producer && target == source)
                {
                    return None;
                }
            }
            _ => {}
        }
    }
    let (assignment, projection) = assignment?;
    let (call, operand) = call?;
    let carrier_read = carrier_read?;
    if operand != carrier_read || !(alias_start.0 < projection.0 && marker.frozen.install.0 < projection.0
        && projection.0 < assignment.0 && assignment.0 < alias_read.0 && alias_read.0 < literal.0
        && literal.0 < carrier_start.0 && carrier_start.0 < carrier_read.0 && carrier_read.0 < call.0)
        || carrier_move.is_some_and(|point| !(carrier_read.0 < point.0 && point.0 < call.0))
        || !facts.projected_reads.get(&projection).copied().unwrap_or(false)
    {
        return None;
    }
    let CfgPointKind::ReadPlace { place: ScalarPlace::Field { field: ScalarFieldReference::Resolved(actual), .. },
        pointer_point: Some(pointer), reads_origin: false, .. } = &cfg.points.get(projection.0)?.kind else { return None };
    if actual != field || !matches!(&cfg.points.get(pointer.0)?.kind,
        CfgPointKind::Read { binding } if binding == &marker.binding)
    {
        return None;
    }
    let reader_site = sites.call_occurrences.iter().find(|site|
        cfg.primary_call_points.get(&site.ordinal) == Some(&call))?;
    let signature = sites.checked_call_signatures.get(&reader_site.ordinal)?;
    let checked_reader = match signature.outputs.outputs.as_slice() {
        outputs if outputs.iter().all(|output| aggregate::ordinary_value(&output.ty) || output.ty == ScalarType::Unit) => None,
        [output @ ScalarOutput { ty: ScalarType::CheckedReference {
            mutability: ScalarReferenceMutability::Shared, inner,
        }, .. }] if aggregate::ordinary_value(inner) => Some(passive_checked_reader(
            cfg, call, &output.ty, facts, proofs, &sites.structure)?),
        _ => return None,
    };
    Some(PassiveDescriptorRead { checked_reader, projection, scalar_projection, literal, call, field: field.clone() })
}

fn passive_checked_reader(
    cfg: &ScalarReferenceCfg,
    call: CfgPointId,
    ty: &ScalarType,
    facts: &aggregate::AggregateFlowFacts,
    proofs: &CallablePointFacts,
    structure: &OccurrenceStructure,
) -> Option<PassiveCheckedReader> {
    let mut bindings = proofs.definitions.iter().filter_map(|(&position, definition)| match definition {
        BindingDefinition::Initialized { bind, value } if *value == call => Some((position, *bind)),
        _ => None,
    });
    let ((block, item, receiver), bind) = bindings.next()?;
    let point = cfg.points.get(bind.0)?;
    let CfgPointKind::Bind { binding } = &point.kind else { return None };
    if bindings.next().is_some() || point.scope != ReferenceScopeId(0) || block != structure.root {
        return None;
    }
    let BlockItemKind::Binding(declaration) = &structure.blocks.get(block.0)?.items.get(item)?.kind else {
        return None;
    };
    let receiver = declaration.receivers().get(receiver)?;
    if receiver.span != binding.declaration_span || &receiver.ty != ty {
        return None;
    }

    let mut dereference = None;
    for point in &cfg.points[bind.0 + 1..] {
        match &point.kind {
            CfgPointKind::ReadPlace { place: ScalarPlace::Dereference { .. }, pointer_point: Some(pointer),
                reads_origin: false, .. }
                if matches!(&cfg.points.get(pointer.0)?.kind, CfgPointKind::Read { binding: actual } if actual == binding) =>
            {
                if dereference.replace((point, *pointer)).is_some() { return None }
            }
            CfgPointKind::Assign { target, .. } | CfgPointKind::Borrow { place: target, .. }
            | CfgPointKind::Move { place: target, .. } | CfgPointKind::DeferredMove { place: target, .. }
                if &target.binding == binding => return None,
            _ => {}
        }
    }
    let (dereference, pointer) = dereference?;
    let mut guarded = false;
    for point in &cfg.points[bind.0 + 1..dereference.id.0] {
        let CfgPointKind::Branch { .. } = &point.kind else { continue };
        let compare = &cfg.points[point.id.0 - 1];
        let Some(&(read, true)) = facts.passive_checked_comparisons.get(&compare.id) else { continue };
        if !compare.successors.contains(&point.id)
            || !matches!(&cfg.points[read.0].kind, CfgPointKind::Read { binding: actual } if actual == binding)
        {
            continue;
        }
        let Some(then) = point.successors.first().and_then(|then| cfg.points.get(then.0)) else { continue };
        if matches!(&then.kind, CfgPointKind::ScopeEnter) && then.scope == dereference.scope
            && then.id.0 < dereference.id.0
        {
            guarded = true;
            break;
        }
    }
    if !guarded || cfg.points[bind.0 + 1..].iter().any(|point| {
        matches!(&point.kind, CfgPointKind::Read { binding: actual } if actual == binding)
            && point.id != pointer && !facts.passive_checked_comparisons.values().any(|(read, _)| *read == point.id)
    }) {
        return None;
    }
    Some(PassiveCheckedReader { binding: binding.clone(), bind, dereference: dereference.id })
}

struct ScalarDescriptorReplay<'a> {
    candidate: &'a ScalarDescriptorInstall,
    passive: Option<&'a PassiveDescriptorRead>,
    invalid: bool,
    exited: bool,
}

impl ScalarDescriptorReplay<'_> {
    fn observe(
        &mut self,
        point: &ReferenceFlowPoint,
        state: &ReferenceEdgeState,
        facts: &[ReferenceOrigin],
    ) {
        let candidate = self.candidate;
        let owns = |id: &ReferenceOriginId| matches!(&facts[id.0], ReferenceOrigin::Fresh { loan, .. }
            if matches!(loan.origin_place.binding.kind, ReferenceBindingKind::CallOutput { point, output }
                if point == candidate.frozen.rhs && output == candidate.output));
        let carries = |origins: Option<&BTreeSet<ReferenceOriginId>>| {
            origins.is_some_and(|origins| origins.iter().any(owns))
        };
        let competing_owner = || candidate.validate_backing && point.possible_origins.as_ref().is_some_and(|origins| {
            origins.iter().any(|id| matches!(&facts[id.0], ReferenceOrigin::Fresh { .. }))
        });
        let reader = self.passive.and_then(|proof| proof.checked_reader.as_ref().map(|reader| (reader, proof.call)));
        let reader_origins = |origins: Option<&BTreeSet<ReferenceOriginId>>, reader_call: CfgPointId| {
            origins.is_some_and(|origins| !origins.is_empty() && origins.iter().all(|id| match &facts[id.0] {
                ReferenceOrigin::Fresh { loan, .. } => matches!(loan.origin_place.binding.kind,
                    ReferenceBindingKind::CallOutput { point, output: 0 } if point == reader_call),
                ReferenceOrigin::Null { .. } => true,
                _ => false,
            }))
        };
        match &point.kind {
            CfgPointKind::Assign { target, rhs_point, previous_origins, .. } if point.id == candidate.frozen.install => {
                self.invalid |= target.binding != candidate.binding || *rhs_point != candidate.frozen.rhs
                    || previous_origins.is_empty()
                    || !previous_origins.iter().all(|id| matches!(&facts[id.0], ReferenceOrigin::Null { .. }))
                    || !carries(point.possible_origins.as_ref())
                    || point.possible_origins.as_ref().is_some_and(|origins| origins.iter().any(|id| {
                        matches!(&facts[id.0], ReferenceOrigin::Invalid { .. })
                    }));
            }
            CfgPointKind::Assign { target, .. } => {
                self.invalid |= target.binding == candidate.binding || carries(point.possible_origins.as_ref()) || competing_owner();
            }
            CfgPointKind::Bind { binding } if reader.is_some_and(|(reader, _)| reader.bind == point.id) => {
                let (reader, call) = reader.expect("exact passive reader binding");
                self.invalid |= binding != &reader.binding || !reader_origins(point.possible_origins.as_ref(), call);
            }
            CfgPointKind::Bind { .. } => {
                self.invalid |= carries(point.possible_origins.as_ref()) || competing_owner();
            }
            CfgPointKind::ReadPlace { pointer_point, .. }
                if reader.is_some_and(|(reader, _)| reader.dereference == point.id) =>
            {
                let (_, call) = reader.expect("exact passive reader dereference");
                self.invalid |= !reader_origins(pointer_point.and_then(|p| state.point_values.get(p)), call);
            }
            CfgPointKind::ReadPlace { pointer_point, .. } if candidate.validate_backing => {
                self.invalid |= !self.passive.is_some_and(|proof| proof.projection == point.id
                        || proof.scalar_projection == Some(point.id))
                    || !pointer_point.and_then(|pointer| state.point_values.get(pointer)).is_some_and(|origins| {
                        !origins.is_empty() && origins.iter().all(owns)
                    });
            }
            CfgPointKind::Borrow { place, .. }
            | CfgPointKind::Move { place, .. }
            | CfgPointKind::DeferredMove { place, .. } => {
                self.invalid |= place.binding == candidate.binding;
            }
            CfgPointKind::Evaluate(ScalarExpression::StructLiteral { .. })
                if self.passive.is_some_and(|proof| proof.literal == point.id) => {}
            CfgPointKind::Evaluate(ScalarExpression::RawAddress { .. } | ScalarExpression::StructLiteral { .. } | ScalarExpression::ArrayLiteral { .. })
            | CfgPointKind::AssignThrough { .. } | CfgPointKind::MoveThrough { .. }
            | CfgPointKind::DeferredMoveThrough { .. } | CfgPointKind::Release { .. } | CfgPointKind::Invalidate { .. } => {
                self.invalid = true;
            }
            CfgPointKind::Call { output, argument_points, .. } => {
                self.invalid |= (candidate.validate_backing && *output == 0 && point.id != candidate.frozen.rhs
                    && !self.passive.is_some_and(|proof| proof.call == point.id))
                    || argument_points.iter().any(|&point| carries(state.point_values.get(point)));
            }
            CfgPointKind::ScopeExit if point.scope == ReferenceScopeId(0) => {
                self.exited = true;
                self.invalid |= !carries(state.bindings.get(&candidate.binding));
                if let Some((reader, call)) = reader {
                    self.invalid |= !reader_origins(state.bindings.get(&reader.binding), call);
                }
            }
            _ => {}
        }
    }
}

struct ReferenceTransferCfg<'a> {
    initial_points: &'a [ReferenceFlowPoint],
    points: &'a mut [ReferenceFlowPoint],
    facts: &'a mut Vec<ReferenceOrigin>,
    allocations: &'a BTreeSet<ReferenceBindingId>,
}

impl<'a> From<&'a mut ScalarReferenceCfg> for ReferenceTransferCfg<'a> {
    fn from(cfg: &'a mut ScalarReferenceCfg) -> Self {
        Self {
            initial_points: &cfg.initial_points,
            points: &mut cfg.points,
            facts: &mut cfg.facts,
            allocations: &cfg.allocations,
        }
    }
}

fn transfer_reference_facts(
    cfg: ReferenceTransferCfg<'_>,
    deferred_policies: &BTreeMap<usize, CopyPolicy>,
    contracts: &HashMap<CfgPointId, &[ReferenceOrigin]>,
    mut aggregate: Option<(
        &aggregate::AggregateFlowFacts,
        &FunctionCallSites,
        &mut aggregate::AggregateFlowResult,
    )>,
    mut descriptor: Option<&mut ScalarDescriptorReplay<'_>>,
) -> Vec<ReferenceAnalysisError> {
    let original_points = cfg.initial_points;
    let grouped_installs = original_points
        .iter()
        .filter_map(|point| match &point.kind {
            CfgPointKind::CaptureAssignmentPrevious { writes } => Some(writes.as_slice()),
            _ => None,
        })
        .flatten()
        .copied()
        .collect::<BTreeSet<_>>();
    let mut last_use = (0..cfg.points.len()).collect::<Vec<_>>();
    let mut strictly_forward = true;
    let mut aggregate_expiry_allowed = aggregate.is_some();
    for (index, point) in original_points.iter().enumerate() {
        strictly_forward = strictly_forward && point.id.0 == index
            && point.successors.iter().all(|successor| successor.0 > index && successor.0 < original_points.len());
        aggregate_expiry_allowed = aggregate_expiry_allowed && strictly_forward
            && !matches!(&point.kind, CfgPointKind::MoveThrough { place, .. }
                if !matches!(place, ScalarPlace::Dereference { .. }));
        let pair;
        let dependencies: &[CfgPointId] = match &point.kind {
            CfgPointKind::Invalidate { address_point, .. }
            | CfgPointKind::Release {
                target: ReleaseTarget::Checked { address_point, .. },
            } => std::slice::from_ref(address_point),
            CfgPointKind::MoveThrough { pointer_point, .. }
            | CfgPointKind::DeferredMoveThrough { pointer_point, .. } => std::slice::from_ref(pointer_point),
            CfgPointKind::Assign { rhs_point, .. } => std::slice::from_ref(rhs_point),
            CfgPointKind::ReturnOutput { value_point, .. } => std::slice::from_ref(value_point),
            CfgPointKind::ConditionalOutput {
                then_point,
                else_point,
            } => {
                pair = [*then_point, *else_point];
                &pair
            }
            CfgPointKind::Call {
                argument_points, ..
            } => argument_points,
            CfgPointKind::AssignThrough {
                rhs_point,
                pointer_point,
                ..
            } => {
                pair = [*rhs_point, *pointer_point];
                &pair
            }
            CfgPointKind::ReadPlace { pointer_point, .. } => pointer_point.as_slice(),
            _ => &[],
        };
        for dependency in dependencies {
            last_use[dependency.0] = point.id.0;
        }
    }
    if !strictly_forward {
        if let Some(descriptor) = descriptor.as_deref_mut() {
            descriptor.invalid = true;
        }
        descriptor = None;
    }
    let aggregate_deadlines = aggregate.as_ref()
        .filter(|_| aggregate_expiry_allowed)
        .map(|(facts, _, _)| facts.value_deadlines(&last_use));
    let mut observed = vec![None::<ReferenceFlowPoint>; cfg.points.len()];
    let mut incoming = vec![Vec::<ReferenceEdgeState>::new(); cfg.points.len()];
    incoming[0].push(ReferenceEdgeState {
        aggregate: aggregate.as_ref().map(|(facts, _, _)| facts.entry_state()),
        ..ReferenceEdgeState::default()
    });
    let mut fallback = (!strictly_forward).then(|| {
        let mut queued = vec![false; cfg.points.len()];
        queued[0] = true;
        (
            vec![Vec::<ReferenceEdgeState>::new(); cfg.points.len()],
            queued,
            std::collections::VecDeque::from([CfgPointId(0)]),
        )
    });
    let mut forward_cursor = 0;
    let mut forward_single_observation = strictly_forward.then(|| vec![false; cfg.points.len()]);
    let mut errors = Vec::new();
    loop {
        let id = if let Some((_, queued, ready)) = &mut fallback {
            let Some(id) = ready.pop_front() else { break };
            queued[id.0] = false;
            id
        } else {
            let Some(offset) = incoming[forward_cursor..].iter().position(|slot| !slot.is_empty()) else {
                break;
            };
            let id = CfgPointId(forward_cursor + offset);
            forward_cursor = id.0 + 1;
            id
        };
        let common_aggregate_cutoff = aggregate_deadlines.as_ref()
            .and_then(|_| original_points[id.0].successors.iter().copied().min());
        let states = std::mem::take(&mut incoming[id.0]);
        let snapshot_required = fallback.is_some() || states.len() != 1
            || !matches!(&original_points[id.0].kind,
                CfgPointKind::Evaluate(_) | CfgPointKind::Call { .. } | CfgPointKind::Branch { .. });
        if let Some(single_observation) = &mut forward_single_observation {
            if matches!(&original_points[id.0].kind, CfgPointKind::MoveThrough { place, .. }
                if !matches!(place, ScalarPlace::Dereference { .. }))
            {
                single_observation[id.0] = states.len() == 1;
            }
        }
        let mut ran_point = false;
        for mut state in states {
            let reset_point = if let Some((visited, _, _)) = &mut fallback {
                if visited[id.0].contains(&state) {
                    continue;
                }
                let already_visited = !visited[id.0].is_empty();
                visited[id.0].push(state.clone());
                already_visited
            } else {
                std::mem::replace(&mut ran_point, true)
            };
            if let (Some((facts, sites, result)), Some(flow)) =
                (&mut aggregate, &mut state.aggregate)
            {
                facts.visit(&original_points[id.0], flow, result, sites, aggregate_deadlines.as_deref());
            }
            let mut move_alternatives = Vec::new();
            if reset_point {
                cfg.points[id.0] = original_points[id.0].clone();
            }
            let invalidation_address = match &cfg.points[id.0].kind {
                CfgPointKind::Invalidate {
                    address_point,
                    address_span,
                    ..
                } => Some((
                    address_span.clone(),
                    state.point_values.get(*address_point).cloned(),
                )),
                CfgPointKind::Release {
                    target:
                        ReleaseTarget::Checked {
                            address_point,
                            address_span,
                            ..
                        },
                } => Some((
                    address_span.clone(),
                    state.point_values.get(*address_point).cloned(),
                )),
                _ => None,
            };
            let move_pointer = match &cfg.points[id.0].kind {
                CfgPointKind::MoveThrough { pointer_point, .. }
                | CfgPointKind::DeferredMoveThrough { pointer_point, .. } => {
                    Some(state.point_values.get(*pointer_point).cloned())
                }
                _ => None,
            };
            let assignment_rhs = match &cfg.points[id.0].kind {
                CfgPointKind::Assign { rhs_point, .. }
                | CfgPointKind::AssignThrough { rhs_point, .. } => {
                    Some(state.point_values.get(*rhs_point).cloned())
                }
                _ => None,
            };
            let assignment_pointer = match &cfg.points[id.0].kind {
                CfgPointKind::AssignThrough { pointer_point, .. } => {
                    Some(state.point_values.get(*pointer_point).cloned())
                }
                _ => None,
            };
            let place_read_pointer = match &cfg.points[id.0].kind {
                CfgPointKind::ReadPlace { pointer_point, .. } => {
                    pointer_point
                        .map(|pointer_point| state.point_values.get(pointer_point).cloned())
                }
                _ => None,
            };
            let call_origins = if let CfgPointKind::Call { output, argument_points, .. } =
                &cfg.points[id.0].kind
            {
                contracts.get(&id).map(|&origins| {
                    let mut results = BTreeSet::new();
                    for origin in origins {
                        let actual = match origin {
                            ReferenceOrigin::BorrowedFrom { parameter, .. } => {
                                if let Some(argument) = state.point_values.get(argument_points[*parameter]) {
                                    results.extend(argument);
                                } else {
                                    errors.push(ReferenceAnalysisError::MissingContext {
                                        source_span: cfg.points[id.0].source_span.clone(),
                                        reason: ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                                    });
                                }
                                continue;
                            }
                            ReferenceOrigin::Fresh { allocation, loan } => {
                                let mut loan = loan.clone();
                                let binding = ReferenceBindingId {
                                    source: cfg.points[id.0].source_span.source.clone(),
                                    function_span: cfg.points[0].source_span.range,
                                    declaration_span: cfg.points[id.0].source_span.range,
                                    block_span: cfg.points[0].source_span.range,
                                    kind: ReferenceBindingKind::CallOutput {
                                        point: id,
                                        output: *output,
                                    },
                                };
                                loan.origin_place.source = binding.source.clone();
                                loan.origin_place.function_span = binding.function_span;
                                loan.origin_place.declaration_span = binding.declaration_span;
                                loan.origin_place.block_span = binding.block_span;
                                loan.origin_place.binding = binding;
                                loan.creation_span = cfg.points[id.0].source_span.range;
                                ReferenceOrigin::Fresh {
                                    allocation: allocation.clone(),
                                    loan,
                                }
                            }
                            ReferenceOrigin::Null { .. } => ReferenceOrigin::Null {
                                span: cfg.points[id.0].source_span.range,
                            },
                            ReferenceOrigin::Invalid {
                                origin_span,
                                conflict_span,
                            } => ReferenceOrigin::Invalid {
                                origin_span: *origin_span,
                                conflict_span: *conflict_span,
                            },
                        };
                        let origin_id = if let Some(index) = cfg.facts.iter().position(|fact| fact == &actual) {
                            ReferenceOriginId(index)
                        } else {
                            let index = cfg.facts.len();
                            cfg.facts.push(actual);
                            ReferenceOriginId(index)
                        };
                        results.insert(origin_id);
                    }
                    results
                })
            } else {
                None
            };
            let point = &mut cfg.points[id.0];
            if let Some(origins) = call_origins {
                point.possible_origins = Some(origins);
            }
            if let CfgPointKind::ReadPlace {
                place,
                candidates,
                reads_origin,
                ..
            } = &mut point.kind
            {
                if let Some(origins) = place_read_pointer {
                    if let Some(origins) = origins.filter(|origins| !origins.is_empty()) {
                        if !*reads_origin {
                            point.possible_origins = Some(origins.clone());
                        }
                        for origin in origins {
                            match &cfg.facts[origin.0] {
                                ReferenceOrigin::Fresh { loan, .. }
                                | ReferenceOrigin::BorrowedFrom { loan, .. } => {
                                    let mut resolved = loan.origin_place.clone();
                                    resolved.place = place.clone();
                                    collect_reference_projections(
                                        place,
                                        Some(loan),
                                        &mut resolved.projections,
                                    );
                                    candidates.push(resolved);
                                }
                                ReferenceOrigin::Null { .. } | ReferenceOrigin::Invalid { .. } => {
                                    if *reads_origin {
                                        errors.push(ReferenceAnalysisError::MissingContext {
                                            source_span: point.source_span.clone(),
                                            reason: ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                                        });
                                    }
                                }
                            }
                        }
                    } else {
                        errors.push(ReferenceAnalysisError::MissingContext {
                            source_span: point.source_span.clone(),
                            reason: ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                        });
                    }
                }
            }
            if let Some(origins) = assignment_pointer {
                if let Some(origins) = origins.filter(|origins| !origins.is_empty()) {
                    let CfgPointKind::AssignThrough {
                        place, candidates, ..
                    } = &mut point.kind
                    else {
                        unreachable!()
                    };
                    for origin in &origins {
                        if matches!(
                            &cfg.facts[origin.0],
                            ReferenceOrigin::Null { .. } | ReferenceOrigin::Invalid { .. }
                        ) {
                            errors.push(ReferenceAnalysisError::MissingContext {
                                source_span: point.source_span.clone(),
                                reason:
                                    ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                            });
                        }
                    }
                    candidates.extend(assignment_pointer_candidates(place, &origins, &cfg.facts));
                } else {
                    errors.push(ReferenceAnalysisError::MissingContext {
                        source_span: point.source_span.clone(),
                        reason: ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                    });
                }
            }
            if let Some(origins) = move_pointer {
                match origins.filter(|origins| !origins.is_empty()) {
                    Some(origins) => {
                        let place = match &point.kind {
                            CfgPointKind::MoveThrough { place, .. }
                            | CfgPointKind::DeferredMoveThrough { place, .. } => place.clone(),
                            _ => unreachable!(),
                        };
                        let mut candidates = Vec::new();
                        for origin in &origins {
                            let loan = match &cfg.facts[origin.0] {
                                ReferenceOrigin::Fresh { loan, .. }
                                | ReferenceOrigin::BorrowedFrom { loan, .. } => loan,
                                ReferenceOrigin::Null { .. } | ReferenceOrigin::Invalid { .. } => {
                                    errors.push(ReferenceAnalysisError::MissingContext {
                                    source_span: point.source_span.clone(),
                                    reason: ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                                });
                                    continue;
                                }
                            };
                            let mut resolved_place = loan.origin_place.clone();
                            resolved_place.place = place.clone();
                            collect_reference_projections(
                                &place,
                                Some(loan),
                                &mut resolved_place.projections,
                            );
                            candidates.push(InvalidationCandidate {
                                origin: *origin,
                                place: resolved_place,
                                loan: loan.clone(),
                            });
                        }
                        point.possible_origins = Some(origins);
                        if let CfgPointKind::MoveThrough {
                            candidates: event_candidates,
                            ..
                        } = &mut point.kind
                        {
                            *event_candidates = candidates;
                        } else if let CfgPointKind::DeferredMoveThrough {
                            candidates: event_candidates,
                            ..
                        } = &mut point.kind
                        {
                            *event_candidates = candidates;
                        }
                    }
                    None => errors.push(ReferenceAnalysisError::MissingContext {
                        source_span: point.source_span.clone(),
                        reason: ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                    }),
                }
            }
            if let Some((address_span, origins)) = invalidation_address {
                if let Some(origins) = origins.filter(|origins| !origins.is_empty()) {
                    let mut candidates = Vec::new();
                    for origin in &origins {
                        let loan = match &cfg.facts[origin.0] {
                            ReferenceOrigin::Fresh { loan, .. }
                            | ReferenceOrigin::BorrowedFrom { loan, .. } => loan,
                            ReferenceOrigin::Null { .. } | ReferenceOrigin::Invalid { .. } => {
                                errors.push(ReferenceAnalysisError::MissingContext {
                                source_span: address_span.clone(),
                                reason:
                                    ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                            });
                                continue;
                            }
                        };
                        candidates.push(InvalidationCandidate {
                            origin: *origin,
                            place: loan.origin_place.clone(),
                            loan: loan.clone(),
                        });
                    }
                    if let CfgPointKind::Invalidate {
                        candidates: event_candidates,
                        ..
                    } = &mut point.kind
                    {
                        *event_candidates = candidates;
                    } else if let CfgPointKind::Release {
                        target:
                            ReleaseTarget::Checked {
                                candidates: event_candidates,
                                ..
                            },
                    } = &mut point.kind
                    {
                        *event_candidates = candidates;
                    }
                    point.possible_origins = Some(origins);
                } else {
                    errors.push(ReferenceAnalysisError::MissingContext {
                        source_span: address_span,
                        reason: ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                    });
                }
            }
            let affected = match &point.kind {
                CfgPointKind::Invalidate { candidates, .. } => Some(candidates.as_slice()),
                CfgPointKind::Release {
                    target: ReleaseTarget::Checked { candidates, .. },
                } => Some(candidates.as_slice()),
                _ => None,
            };
            if let Some(candidates) = affected {
                for candidate in candidates {
                    let origins = conflicting_live_loan(
                        original_points,
                        &cfg.facts,
                        &state,
                        id,
                        &candidate.place,
                        Some(candidate.origin),
                    );
                    if !origins.is_empty() {
                        errors.push(ReferenceAnalysisError::ConflictingPlace {
                            source_span: point.source_span.clone(),
                            origins,
                        });
                    }
                }
                if let CfgPointKind::Invalidate { operation, .. } = &point.kind {
                    for binding in candidates.iter().map(|candidate| &candidate.place.binding) {
                        match operation {
                            CoreOperationId::Invalidate => {
                                state.invalidated.insert(binding.clone());
                            }
                            CoreOperationId::Rebind => {
                                state.invalidated.remove(binding);
                            }
                            _ => unreachable!("resolved invalidation operation"),
                        }
                    }
                }
                if let CfgPointKind::Release {
                    target: ReleaseTarget::Checked { address_span, .. },
                } = &point.kind
                {
                    for binding in candidates
                        .iter()
                        .map(|candidate| &candidate.place.binding)
                        .collect::<BTreeSet<_>>()
                    {
                        if !cfg.allocations.contains(binding) {
                            errors.push(ReferenceAnalysisError::MissingContext {
                                source_span: address_span.clone(),
                                reason:
                                    ReferenceAnalysisErrorReason::MissingRequiredDereferenceOrigin,
                            });
                        } else if !state.released.insert(binding.clone()) {
                            errors.push(ReferenceAnalysisError::MissingContext {
                                source_span: point.source_span.clone(),
                                reason: ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                            });
                        }
                    }
                }
                for origins in state.bindings.values_mut() {
                    origins.retain(|origin| {
                        let place = match &cfg.facts[origin.0] {
                            ReferenceOrigin::Fresh { loan, .. }
                            | ReferenceOrigin::BorrowedFrom { loan, .. } => &loan.origin_place,
                            ReferenceOrigin::Null { .. } | ReferenceOrigin::Invalid { .. } => {
                                return true;
                            }
                        };
                        !candidates.iter().any(|candidate| {
                            place.binding == candidate.place.binding
                                && place.projections.starts_with(&candidate.place.projections)
                        })
                    });
                }
                state.projected.retain(|known| {
                    !candidates
                        .iter()
                        .any(|candidate| reference_places_overlap(&known.place, &candidate.place))
                });
            }
            if let CfgPointKind::Release {
                target: ReleaseTarget::Raw { binding },
            } = &point.kind
            {
                if !state.released.insert(binding.clone()) {
                    errors.push(ReferenceAnalysisError::MissingContext {
                        source_span: point.source_span.clone(),
                        reason: ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                    });
                }
                for origins in state.bindings.values_mut() {
                    origins.retain(|origin| match &cfg.facts[origin.0] {
                        ReferenceOrigin::Fresh { loan, .. }
                        | ReferenceOrigin::BorrowedFrom { loan, .. } => {
                            &loan.origin_place.binding != binding
                        }
                        ReferenceOrigin::Null { .. } | ReferenceOrigin::Invalid { .. } => true,
                    });
                }
                state
                    .projected
                    .retain(|known| &known.place.binding != binding);
            }
            if let CfgPointKind::CaptureAssignmentPrevious { writes } = &point.kind {
                for write in writes {
                    let origins = match &original_points[write.0].kind {
                        CfgPointKind::Assign { target, .. } => {
                            previous_place_origins(&state, &cfg.facts, target)
                        }
                        CfgPointKind::AssignThrough {
                            place,
                            pointer_point,
                            ..
                        } => {
                            let candidates = match state.point_values.get(*pointer_point) {
                                Some(origins) => {
                                    assignment_pointer_candidates(place, origins, &cfg.facts)
                                }
                                None => Vec::new(),
                            };
                            previous_candidate_origins(&state, &cfg.facts, &candidates)
                        }
                        _ => unreachable!("captured operation is an assignment install"),
                    };
                    state.assignment_previous.insert(*write, origins);
                }
            }
            let previous = match &point.kind {
                CfgPointKind::Assign { target, .. } => Some(if grouped_installs.contains(&id) {
                    state
                        .assignment_previous
                        .remove(&id)
                        .expect("grouped assignment previous origins")
                } else {
                    previous_place_origins(&state, &cfg.facts, target)
                }),
                CfgPointKind::AssignThrough { candidates, .. } => {
                    Some(if grouped_installs.contains(&id) {
                        state
                            .assignment_previous
                            .remove(&id)
                            .expect("grouped assignment previous origins")
                    } else {
                        previous_candidate_origins(&state, &cfg.facts, candidates)
                    })
                }
                _ => None,
            };
            if let Some(origins) = previous {
                match &mut point.kind {
                    CfgPointKind::Assign {
                        previous_origins,
                        previous_loans,
                        ..
                    }
                    | CfgPointKind::AssignThrough {
                        previous_origins,
                        previous_loans,
                        ..
                    } => {
                        *previous_loans = previous_origin_loans(&origins, &cfg.facts);
                        *previous_origins = origins;
                    }
                    _ => unreachable!("assignment previous origins"),
                }
            }
            let read_places = match &point.kind {
                CfgPointKind::ReadPlace { candidates, .. } => candidates.as_slice(),
                _ => &[],
            };
            for place in read_places {
                if unavailable_place(&state, place)
                    || state.released.contains(&place.binding)
                    || state.invalidated.contains(&place.binding)
                {
                    errors.push(ReferenceAnalysisError::ConflictingPlace {
                        source_span: point.source_span.clone(),
                        origins: unavailable_origins(&state, place),
                    });
                }
            }
            match &point.kind {
                CfgPointKind::Move {
                    place,
                    ty:
                        ScalarType::Struct(_)
                        | ScalarType::Array { .. }
                        | ScalarType::RuntimeArray { .. },
                    ..
                }
                | CfgPointKind::DeferredMove { place, .. }
                    if matches!(point.kind, CfgPointKind::Move { .. })
                        || deferred_policies.get(&id.0) == Some(&CopyPolicy::Move) =>
                {
                    let place = available_place(place);
                    let mut origins = unavailable_origins(&state, &place);
                    origins.extend(conflicting_live_loan(
                        original_points,
                        &cfg.facts,
                        &state,
                        id,
                        &place,
                        None,
                    ));
                    if !origins.is_empty() {
                        errors.push(ReferenceAnalysisError::ConflictingPlace {
                            source_span: point.source_span.clone(),
                            origins,
                        });
                    }
                    if !state.moved.iter().any(|(moved, _)| moved == &place) {
                        state.moved.push((place, point.source_span.clone()));
                    }
                }
                CfgPointKind::MoveThrough { place: through, candidates, .. }
                | CfgPointKind::DeferredMoveThrough { place: through, candidates, .. }
                    if matches!(point.kind, CfgPointKind::MoveThrough { .. })
                        || deferred_policies.get(&id.0) == Some(&CopyPolicy::Move) =>
                {
                    let singleton = candidates.len() == 1;
                    for candidate in candidates {
                        let place = available_place(&candidate.place);
                        let mut origins = unavailable_origins(&state, &place);
                        origins.extend(conflicting_live_loan(
                            original_points,
                            &cfg.facts,
                            &state,
                            id,
                            &place,
                            Some(candidate.origin),
                        ));
                        if !origins.is_empty() {
                            errors.push(ReferenceAnalysisError::ConflictingPlace {
                                source_span: point.source_span.clone(),
                                origins,
                            });
                        }
                        let move_origin = || {
                            if matches!(through, ScalarPlace::Dereference { .. }) {
                                SourceSpan::new(candidate.place.source.clone(), candidate.loan.creation_span)
                            } else {
                                point.source_span.clone()
                            }
                        };
                        if singleton {
                            if !state.moved.iter().any(|(moved, _)| moved == &place) {
                                state.moved.push((place, move_origin()));
                            }
                        } else if !move_alternatives.iter().any(|(moved, _)| moved == &place) {
                            move_alternatives.push((place, move_origin()));
                        }
                    }
                }
                CfgPointKind::Assign { target, .. } => {
                    let target = available_place(target);
                    if !target.projections.is_empty() {
                        let origins = conflicting_live_loan(
                            original_points,
                            &cfg.facts,
                            &state,
                            id,
                            &target,
                            None,
                        );
                        if !origins.is_empty() {
                            errors.push(ReferenceAnalysisError::ConflictingPlace {
                                source_span: point.source_span.clone(),
                                origins,
                            });
                        }
                    }
                    state.moved.retain(|(moved, _)| {
                        moved.binding != target.binding
                            || !moved.projections.starts_with(&target.projections)
                    });
                }
                CfgPointKind::AssignThrough { candidates, .. } => {
                    for candidate in candidates {
                        let target = available_place(&candidate.place);
                        let origins = conflicting_live_loan(
                            original_points,
                            &cfg.facts,
                            &state,
                            id,
                            &target,
                            Some(candidate.origin),
                        );
                        if !origins.is_empty() {
                            errors.push(ReferenceAnalysisError::ConflictingPlace {
                                source_span: point.source_span.clone(),
                                origins,
                            });
                        }
                        state.moved.retain(|(moved, _)| {
                            moved.binding != target.binding
                                || !moved.projections.starts_with(&target.projections)
                        });
                    }
                }
                _ => {}
            }
            let checked_value = match &point.kind {
                CfgPointKind::ReturnOutput { value_point, .. } => {
                    state.point_values.get(*value_point).cloned()
                }
                CfgPointKind::ReadPlace {
                    reads_origin: false,
                    ..
                } => None,
                CfgPointKind::ReadPlace {
                    candidates,
                    reads_origin: true,
                    ..
                } => {
                    let mut read = BTreeSet::new();
                    for candidate in candidates {
                        let matching = state
                            .projected
                            .iter()
                            .filter(|known| {
                                reference_places_same(&known.place, candidate)
                                    && !known.uninitialized
                            })
                            .collect::<Vec<_>>();
                        if matching.is_empty() {
                            errors.push(ReferenceAnalysisError::MissingOrigin {
                                source_span: point.source_span.clone(),
                                binding_id: candidate.binding.clone(),
                                reason: ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                            });
                        }
                        for known in matching {
                            read.extend(&known.origins);
                        }
                    }
                    if read.is_empty() {
                        None
                    } else {
                        Some(read)
                    }
                }
                CfgPointKind::Read { binding } => {
                    if state
                        .moved
                        .iter()
                        .any(|(place, _)| &place.binding == binding)
                    {
                        errors.push(ReferenceAnalysisError::ConflictingPlace {
                            source_span: point.source_span.clone(),
                            origins: state
                                .moved
                                .iter()
                                .filter(|(place, _)| &place.binding == binding)
                                .map(|(_, origin)| origin.clone())
                                .collect(),
                        });
                    }
                    if state.released.contains(binding) || state.invalidated.contains(binding) {
                        errors.push(ReferenceAnalysisError::MissingOrigin {
                            source_span: point.source_span.clone(),
                            binding_id: binding.clone(),
                            reason: ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                        });
                    }
                    if point
                        .possible_origins
                        .as_ref()
                        .is_some_and(BTreeSet::is_empty)
                    {
                        None
                    } else {
                        match state.bindings.get(binding).filter(|origins| {
                            !origins.is_empty() && !state.uninitialized.contains(binding)
                        }) {
                            Some(origins) => Some(origins.clone()),
                            None => {
                                errors.push(ReferenceAnalysisError::MissingOrigin {
                                    source_span: point.source_span.clone(),
                                    binding_id: binding.clone(),
                                    reason:
                                        ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                                });
                                None
                            }
                        }
                    }
                }
                CfgPointKind::Bind { binding }
                    if point.possible_origins.is_none()
                        || point
                            .possible_origins
                            .as_ref()
                            .is_some_and(|set| !set.is_empty()) =>
                {
                    let rhs = if point.possible_origins.is_none() {
                        state.value.as_ref()
                    } else {
                        point.possible_origins.as_ref()
                    };
                    match rhs.filter(|origins| !origins.is_empty()) {
                        Some(origins) => {
                            let origins = origins.clone();
                            state.bindings.insert(binding.clone(), origins.clone());
                            state.uninitialized.remove(binding);
                            Some(origins)
                        }
                        None => {
                            errors.push(ReferenceAnalysisError::MissingOrigin {
                                source_span: point.source_span.clone(),
                                binding_id: binding.clone(),
                                reason: ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                            });
                            None
                        }
                    }
                }
                CfgPointKind::Assign {
                    target,
                    previous_origins,
                    ..
                } => {
                    let binding = &target.binding;
                    if target.projections.is_empty() {
                        state.bindings.remove(binding);
                        state
                            .projected
                            .retain(|known| &known.place.binding != binding);
                        state.uninitialized.remove(binding);
                        state.released.remove(binding);
                        state.invalidated.remove(binding);
                    } else {
                        for origins in state.bindings.values_mut() {
                            origins.retain(|origin| !previous_origins.contains(origin));
                        }
                        state
                            .projected
                            .retain(|known| !reference_places_overlap(&known.place, target));
                    }
                    if point.possible_origins.is_none()
                        || point
                            .possible_origins
                            .as_ref()
                            .is_some_and(|set| !set.is_empty())
                    {
                        match assignment_rhs
                            .flatten()
                            .filter(|origins| !origins.is_empty())
                        {
                            Some(origins) => {
                                if target.projections.is_empty() {
                                    state.bindings.insert(binding.clone(), origins.clone());
                                } else {
                                    write_projected_reference(&mut state, target, &origins);
                                }
                                Some(origins)
                            }
                            None => {
                                errors.push(ReferenceAnalysisError::MissingOrigin {
                                    source_span: point.source_span.clone(),
                                    binding_id: binding.clone(),
                                    reason:
                                        ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                                });
                                None
                            }
                        }
                    } else {
                        None
                    }
                }
                CfgPointKind::AssignThrough {
                    candidates,
                    previous_origins,
                    ..
                } => {
                    for origins in state.bindings.values_mut() {
                        origins.retain(|origin| !previous_origins.contains(origin));
                    }
                    let rhs = assignment_rhs
                        .flatten()
                        .filter(|origins| !origins.is_empty());
                    for candidate in candidates {
                        state.projected.retain(|known| {
                            !reference_places_overlap(&known.place, &candidate.place)
                        });
                    }
                    if point
                        .possible_origins
                        .as_ref()
                        .is_none_or(|origins| !origins.is_empty())
                    {
                        if let Some(origins) = &rhs {
                            for candidate in candidates {
                                write_projected_reference(&mut state, &candidate.place, origins);
                            }
                        } else {
                            errors.push(ReferenceAnalysisError::MissingContext {
                                source_span: point.source_span.clone(),
                                reason: ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                            });
                        }
                    }
                    rhs
                }
                CfgPointKind::Evaluate(_)
                | CfgPointKind::Borrow { .. }
                | CfgPointKind::Call { .. } => {
                    if let CfgPointKind::Borrow { place, .. } = &point.kind {
                        if state.released.contains(&place.binding) {
                            errors.push(ReferenceAnalysisError::MissingContext {
                                source_span: point.source_span.clone(),
                                reason: ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                            });
                        }
                    }
                    if point.possible_origins.is_none() {
                        state.value.clone()
                    } else {
                        point.possible_origins.clone().filter(|set| !set.is_empty())
                    }
                }
                CfgPointKind::Join if point.possible_origins.is_none() => state.value.clone(),
                CfgPointKind::ConditionalOutput {
                    then_point,
                    else_point,
                } => {
                    let then_value = state.point_values.get(*then_point);
                    let else_value = state.point_values.get(*else_point);
                    debug_assert!(then_value.is_none() || else_value.is_none());
                    then_value.or(else_value).cloned()
                }
                CfgPointKind::Return => Some(
                    state
                        .return_outputs
                        .values()
                        .flat_map(|origins| origins.iter().copied())
                        .collect(),
                ),
                _ => None,
            };
            if matches!(point.kind, CfgPointKind::ReturnOutput { checked: true, .. })
                && checked_value.as_ref().is_none_or(BTreeSet::is_empty)
            {
                errors.push(ReferenceAnalysisError::MissingContext {
                    source_span: point.source_span.clone(),
                    reason: ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                });
            }
            if let (CfgPointKind::ReturnOutput { checked: true, .. }, Some(origins)) =
                (&point.kind, &checked_value)
            {
                for origin in origins {
                    let loan = match &cfg.facts[origin.0] {
                        ReferenceOrigin::Fresh { loan, .. }
                        | ReferenceOrigin::BorrowedFrom { loan, .. } => loan,
                        ReferenceOrigin::Null { .. } | ReferenceOrigin::Invalid { .. } => continue,
                    };
                    if unavailable_place(&state, &loan.origin_place)
                        || state.released.contains(&loan.origin_place.binding)
                        || state.invalidated.contains(&loan.origin_place.binding)
                    {
                        errors.push(ReferenceAnalysisError::ConflictingPlace {
                            source_span: point.source_span.clone(),
                            origins: vec![SourceSpan::new(
                                loan.origin_place.source.clone(),
                                loan.creation_span,
                            )],
                        });
                    }
                }
            }
            if let (CfgPointKind::ReturnOutput { output, .. }, Some(origins)) =
                (&point.kind, &checked_value)
            {
                if !origins.is_empty() {
                    state.return_outputs.insert(*output, origins.clone());
                }
            }
            if matches!(
                point.kind,
                CfgPointKind::Read { .. }
                    | CfgPointKind::ReadPlace {
                        reads_origin: true,
                        ..
                    }
                    | CfgPointKind::Bind { .. }
                    | CfgPointKind::Assign { .. }
                    | CfgPointKind::AssignThrough { .. }
                    | CfgPointKind::ReturnOutput { .. }
                    | CfgPointKind::Return
            ) || point.possible_origins.is_none()
            {
                point.possible_origins = checked_value.clone();
            }
            if let Some(descriptor) = descriptor.as_deref_mut() {
                descriptor.observe(point, &state, &cfg.facts);
            }
            match &point.kind {
                CfgPointKind::ScopeExit => {
                    state
                        .bindings
                        .retain(|binding, _| binding.block_span != point.source_span.range);
                    state
                        .uninitialized
                        .retain(|binding| binding.block_span != point.source_span.range);
                    state
                        .moved
                        .retain(|(place, _)| place.binding.block_span != point.source_span.range);
                    state
                        .released
                        .retain(|binding| binding.block_span != point.source_span.range);
                    state
                        .invalidated
                        .retain(|binding| binding.block_span != point.source_span.range);
                    state
                        .projected
                        .retain(|known| known.place.binding.block_span != point.source_span.range);
                }
                CfgPointKind::Read { .. }
                | CfgPointKind::ReadPlace { .. }
                | CfgPointKind::Join
                | CfgPointKind::Evaluate(_)
                | CfgPointKind::Call { .. }
                | CfgPointKind::Borrow { .. }
                | CfgPointKind::Bind { .. }
                | CfgPointKind::Assign { .. } => state.value = checked_value,
                CfgPointKind::AssignThrough { .. } => state.value = checked_value,
                _ => {}
            }
            state
                .point_values
                .record(id, &point.possible_origins, &last_use);
            if let Some(previous) = &mut observed[id.0] {
                if let Some(origins) = &point.possible_origins {
                    previous
                        .possible_origins
                        .get_or_insert_with(BTreeSet::new)
                        .extend(origins);
                }
                match (&mut previous.kind, &point.kind) {
                    (
                        CfgPointKind::Release {
                            target:
                                ReleaseTarget::Checked {
                                    candidates: known, ..
                                },
                        },
                        CfgPointKind::Release {
                            target: ReleaseTarget::Checked { candidates, .. },
                        },
                    )
                    | (
                        CfgPointKind::Invalidate {
                            candidates: known, ..
                        },
                        CfgPointKind::Invalidate { candidates, .. },
                    )
                    | (
                        CfgPointKind::AssignThrough {
                            candidates: known, ..
                        },
                        CfgPointKind::AssignThrough { candidates, .. },
                    )
                    | (
                        CfgPointKind::MoveThrough {
                            candidates: known, ..
                        },
                        CfgPointKind::MoveThrough { candidates, .. },
                    )
                    | (
                        CfgPointKind::DeferredMoveThrough {
                            candidates: known, ..
                        },
                        CfgPointKind::DeferredMoveThrough { candidates, .. },
                    ) => {
                        for candidate in candidates {
                            if !known.contains(candidate) {
                                known.push(candidate.clone());
                            }
                        }
                    }
                    (
                        CfgPointKind::ReadPlace {
                            candidates: known, ..
                        },
                        CfgPointKind::ReadPlace { candidates, .. },
                    ) => {
                        for candidate in candidates {
                            if !known.contains(candidate) {
                                known.push(candidate.clone());
                            }
                        }
                    }
                    (
                        CfgPointKind::Assign {
                            previous_origins: known,
                            previous_loans: loans,
                            ..
                        },
                        CfgPointKind::Assign {
                            previous_origins,
                            previous_loans,
                            ..
                        },
                    ) => {
                        known.extend(previous_origins);
                        for loan in previous_loans {
                            if !loans.contains(loan) {
                                loans.push(loan.clone());
                            }
                        }
                    }
                    _ => {}
                }
                if let (
                    CfgPointKind::AssignThrough {
                        previous_origins: known,
                        previous_loans: loans,
                        ..
                    },
                    CfgPointKind::AssignThrough {
                        previous_origins,
                        previous_loans,
                        ..
                    },
                ) = (&mut previous.kind, &point.kind)
                {
                    known.extend(previous_origins);
                    for loan in previous_loans {
                        if !loans.contains(loan) {
                            loans.push(loan.clone());
                        }
                    }
                }
            } else if snapshot_required {
                observed[id.0] = Some(point.clone());
            }
            if let (Some(cutoff), Some(last_use), Some(flow)) =
                (common_aggregate_cutoff, &aggregate_deadlines, &mut state.aggregate)
            {
                flow.expire_before(cutoff, last_use);
            }
            let prune_for_successor = |next: &mut ReferenceEdgeState, successor| {
                if common_aggregate_cutoff.is_some_and(|cutoff| cutoff < successor) {
                    if let (Some(last_use), Some(flow)) = (&aggregate_deadlines, &mut next.aggregate) {
                        flow.expire_before(successor, last_use);
                    }
                }
            };
            let mut state = Some(state);
            let mut successors = point.successors.iter().peekable();
            while let Some(successor) = successors.next() {
                let slot = &mut incoming[successor.0];
                if move_alternatives.is_empty() {
                    let mut next = if successors.peek().is_none() {
                        state.take().expect("one state for the final successor")
                    } else {
                        state.as_ref().expect("state for remaining successors").clone()
                    };
                    if successor.0 <= id.0 {
                        next.point_values.clear_from(*successor);
                    }
                    prune_for_successor(&mut next, *successor);
                    if fallback.as_ref().is_none_or(|(visited, _, _)| !visited[successor.0].contains(&next))
                        && !slot.contains(&next) {
                        slot.push(next);
                    }
                } else {
                    for (place, origin) in &move_alternatives {
                        let mut next = state.as_ref().expect("state for move alternatives").clone();
                        if !next.moved.iter().any(|(moved, _)| moved == place) {
                            next.moved.push((place.clone(), origin.clone()));
                        }
                        if successor.0 <= id.0 {
                            next.point_values.clear_from(*successor);
                        }
                        prune_for_successor(&mut next, *successor);
                        if fallback.as_ref().is_none_or(|(visited, _, _)| !visited[successor.0].contains(&next))
                            && !slot.contains(&next) {
                            slot.push(next);
                        }
                    }
                }
                if let Some((_, queued, ready)) = &mut fallback {
                    if !slot.is_empty() && !queued[successor.0] {
                        queued[successor.0] = true;
                        ready.push_back(*successor);
                    }
                }
            }
        }
    }
    for (point, observed) in cfg.points.iter_mut().zip(observed) {
        let Some(mut observed) = observed else { continue };
        observed.kind = match observed.kind {
            CfgPointKind::MoveThrough { place, ty, mut candidates, .. }
                if !matches!(place, ScalarPlace::Dereference { .. })
                    && candidates.len() == 1
                    && fallback.as_ref().map_or_else(
                        || forward_single_observation.as_ref().is_some_and(|single| single[observed.id.0]),
                        |(visited, _, _)| visited[observed.id.0].len() == 1,
                    )
                    && observed.possible_origins.as_ref().is_some_and(|origins| origins.len() == 1) =>
            {
                let candidate = candidates.pop().unwrap();
                CfgPointKind::Move {
                    owner: candidate.place.binding.clone(),
                    place: candidate.place,
                    ty,
                }
            }
            kind => kind,
        };
        *point = observed;
    }
    let mut unique = Vec::new();
    for error in errors {
        if !unique.contains(&error) {
            unique.push(error);
        }
    }
    unique
}

fn synthetic_member_place(
    receiver: &str,
    receiver_span: ByteSpan,
    field: &ScalarStructFieldId,
    span: ByteSpan,
) -> ScalarPlace {
    ScalarPlace::Field {
        base: Box::new(ScalarPlace::Name {
            name: receiver.to_owned(),
            span: receiver_span,
        }),
        field: ScalarFieldReference::Resolved(field.clone()),
        span,
    }
}

fn reference_root(place: &ScalarPlace) -> &ScalarPlace {
    match place {
        ScalarPlace::Contextual { .. } => place,
        ScalarPlace::Name { .. } | ScalarPlace::Dereference { .. } => place,
        ScalarPlace::Field { base, .. } | ScalarPlace::Index { base, .. } => reference_root(base),
    }
}

fn collect_reference_projections(
    place: &ScalarPlace,
    parent: Option<&ReferenceLoanId>,
    projections: &mut Vec<ReferencePlaceProjection>,
) {
    match place {
        ScalarPlace::Contextual { .. } => {},
        ScalarPlace::Name { .. } => {}
        ScalarPlace::Dereference { .. } => {
            if let Some(parent) = parent {
                projections.push(ReferencePlaceProjection::Dereference(Box::new(
                    parent.clone(),
                )));
            }
        }
        ScalarPlace::Field { base, field, .. } => {
            collect_reference_projections(base, parent, projections);
            projections.push(ReferencePlaceProjection::Field(field.clone()));
        }
        ScalarPlace::Index { base, index, .. } => {
            collect_reference_projections(base, parent, projections);
            projections.push(ReferencePlaceProjection::Index(*index.clone()));
        }
    }
}

pub(super) fn reference_places_overlap(left: &ReferencePlaceId, right: &ReferencePlaceId) -> bool {
    if left.binding != right.binding {
        return false;
    }
    for (left, right) in left.projections.iter().zip(&right.projections) {
        match (left, right) {
            (
                ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(left)),
                ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(right)),
            ) if left != right => return false,
            (
                ReferencePlaceProjection::Index(ScalarExpression::Integer { value: left, .. }),
                ReferencePlaceProjection::Index(ScalarExpression::Integer { value: right, .. }),
            ) if left != right => return false,
            _ => {}
        }
    }
    true
}

struct CallResolutionModule<'a> {
    source: &'a SourceIdentity,
    items: &'a [ScalarItem],
    namespace_bindings: &'a [ScalarNamespaceBinding],
    structs: &'a [ScalarStruct],
}

impl<'a> CallResolutionModule<'a> {
    fn program(program: &'a ScalarProgram) -> Self {
        Self {
            source: &program.source,
            items: &program.items,
            namespace_bindings: &[],
            structs: &program.structs,
        }
    }

    fn module(module: &'a ScalarModule) -> Self {
        Self {
            source: &module.source,
            items: &module.items,
            namespace_bindings: &module.namespace_bindings,
            structs: &module.structs,
        }
    }
}

#[derive(Default)]
struct CallDeclarationIndex<'a> {
    modules: HashMap<&'a SourceIdentity, CallDeclarationHeaders<'a>>,
    structs: BTreeMap<&'a ScalarStructId, &'a ScalarStruct>,
    #[cfg(feature = "internal-checker")]
    checker_proof_targets: HashSet<(&'a SourceIdentity, ByteSpan)>,
    #[cfg(feature = "internal-checker")]
    nested_proof_watch: HashMap<(&'a SourceIdentity, ByteSpan), ProofTargetUse>,
    #[cfg(feature = "internal-checker")]
    nested_scalar_work: std::cell::Cell<usize>,
    #[cfg(feature = "internal-checker")]
    nested_scalar_sources: HashSet<&'a SourceIdentity>,
    #[cfg(feature = "internal-checker")]
    nested_scalar_routes: std::cell::RefCell<NestedScalarRoutes>,
    #[cfg(feature = "internal-checker")]
    has_callable_value_uses: std::cell::Cell<bool>,
}

#[cfg(feature = "internal-checker")]
type NestedScalarCallable = (usize, usize);

#[cfg(feature = "internal-checker")]
#[derive(Default)]
struct NestedScalarRoutes {
    callers: HashMap<NestedScalarCallable, Vec<NestedScalarCallable>>,
    exhausted: bool,
}

#[cfg(feature = "internal-checker")]
struct NestedScalarCaller {
    owner: NestedScalarCallable,
    unit: bool,
    callees: Vec<NestedScalarCallable>,
}

#[cfg(feature = "internal-checker")]
struct ProofTargetUse {
    declaration: (usize, usize),
    exact_scalar: bool,
    qualified_scalar: bool,
    nested: std::cell::RefCell<NestedProofUses>,
}

#[cfg(feature = "internal-checker")]
#[derive(Default)]
struct NestedProofUses {
    exact_scalar_sites: HashSet<SourceSpan>,
    unsupported: bool,
}

#[derive(Default)]
struct CallDeclarationHeaders<'a> {
    namespaces: HashMap<&'a str, &'a SourceIdentity>,
    functions: HashMap<&'a str, (ByteSpan, CallFunctionKind, (usize, usize))>,
    bindings: HashMap<&'a str, CallBindingHeader<'a>>,
    externs: HashMap<&'a str, HashMap<&'a str, &'a ScalarExternFunction>>,
    value_tokens: HashMap<&'a str, ByteSpan>,
}

struct CallBindingHeader<'a> {
    span: ByteSpan,
    ty: &'a ScalarType,
    module_member: bool,
}

#[derive(Clone, Copy)]
enum CallFunctionKind {
    Ordinary,
    Generic,
    Overload,
}

enum CallDeclaration<'a> {
    Function(
        &'a SourceIdentity,
        ByteSpan,
        CallFunctionKind,
        (usize, usize),
    ),
    Binding(&'a SourceIdentity, ByteSpan),
    Extern(&'a SourceIdentity, &'a ScalarExternFunction),
}

impl<'a> CallDeclarationIndex<'a> {
    fn new(modules: &[CallResolutionModule<'a>]) -> Self {
        let mut index = Self::default();
        for (module_ordinal, module) in modules.iter().enumerate() {
            let mut headers = CallDeclarationHeaders::default();
            for binding in module.namespace_bindings {
                headers
                    .namespaces
                    .entry(&binding.binding)
                    .or_insert(&binding.target);
            }
            for (item_ordinal, item) in module.items.iter().enumerate() {
                match item {
                    ScalarItem::Function(function) => {
                        headers
                            .value_tokens
                            .insert(&function.name, function.name_span);
                        let kind = if !function.overload_arms.is_empty() {
                            CallFunctionKind::Overload
                        } else if !function.generic_parameters.is_empty() {
                            CallFunctionKind::Generic
                        } else {
                            CallFunctionKind::Ordinary
                        };
                        headers.functions.insert(
                            &function.name,
                            (function.name_span, kind, (module_ordinal, item_ordinal)),
                        );
                    }
                    ScalarItem::Binding(binding) => {
                        headers
                            .value_tokens
                            .insert(&binding.name, binding.name_span);
                        headers.bindings.insert(
                            &binding.name,
                            CallBindingHeader {
                                span: binding.name_span,
                                ty: &binding.declared_type,
                                module_member: true,
                            },
                        );
                        for receiver in binding.receivers.iter().skip(1) {
                            headers
                                .value_tokens
                                .insert(&receiver.name, receiver.name_span);
                            headers.bindings.insert(
                                &receiver.name,
                                CallBindingHeader {
                                    span: receiver.name_span,
                                    ty: &receiver.ty,
                                    module_member: false,
                                },
                            );
                        }
                    }
                    ScalarItem::Extern(group) => {
                        headers
                            .value_tokens
                            .insert(&group.binding, group.binding_span);
                        headers.externs.entry(&group.binding).or_insert_with(|| {
                            let mut members = HashMap::new();
                            for function in &group.functions {
                                members
                                    .entry(function.name.as_str())
                                    .or_insert(function);
                            }
                            members
                        });
                    }
                    ScalarItem::Namespace(namespace) => {
                        headers
                            .value_tokens
                            .insert(&namespace.binding, namespace.binding_span);
                    }
                    ScalarItem::Executable(_) => {}
                }
            }
            index.modules.entry(module.source).or_insert(headers);
            for structure in module.structs {
                index.structs.entry(&structure.id).or_insert(structure);
            }
        }
        index
    }

    #[cfg(feature = "internal-checker")]
    fn record_nested_proof_use(&self, caller: &SourceIdentity, target: &ResolvedCallTarget, ordinary_span: Option<ByteSpan>) {
        if self.nested_proof_watch.is_empty() { return; }
        let ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete: ConcreteCallSelection::Declaration } =
            target else { return; };
        if caller.project != source.project || caller.package != source.package { return; }
        if let Some(watched) = self.nested_proof_watch.get(&(source, *declaration_span)) {
            let mut nested = watched.nested.borrow_mut();
            if let Some(span) = ordinary_span.filter(|_| watched.exact_scalar && (caller == source || watched.qualified_scalar)) {
                let mut work = self.nested_scalar_work.get();
                let charged = super::checker_flow::charge_call_work(&mut work, 1).is_some();
                self.nested_scalar_work.set(work);
                if charged {
                    nested.exact_scalar_sites.insert(SourceSpan::new(caller.clone(), span));
                    return;
                }
            }
            nested.unsupported = true;
        }
    }

    #[cfg(feature = "internal-checker")]
    fn nested_scalar_caller(&self, source: &SourceIdentity, function: &ScalarFunction) -> Option<NestedScalarCaller> {
        if !self.nested_scalar_sources.contains(source) { return None; }
        let ScalarType::Callable { outputs, parameters } = &function.signature else { return None; };
        let [out] = outputs.outputs.as_slice() else { return None; };
        if !super::checker_flow::named_nested_scalar_parameters(parameters, &out.ty) { return None; }
        let &(span, CallFunctionKind::Ordinary, owner) = self.modules.get(source)?.functions.get(function.name.as_str())?
            else { return None; };
        (span == function.name_span).then_some(NestedScalarCaller {
            owner, unit: out.ty == ScalarType::Unit, callees: Vec::new(),
        })
    }

    fn callable(
        &self,
        source: &'a SourceIdentity,
        receiver: Option<&str>,
        name: &str,
    ) -> Option<CallDeclaration<'a>> {
        let local = self.modules.get(source)?;
        let (source, headers) = match receiver {
            None => (source, local),
            Some(receiver) => match local.namespaces.get(receiver) {
                Some(target) if !is_module_private_name(name) => {
                    (*target, self.modules.get(target)?)
                }
                Some(_) => return None,
                None => {
                    return Some(CallDeclaration::Extern(
                        source,
                        *local.externs.get(receiver)?.get(name)?,
                    ))
                }
            },
        };
        if let Some(&(span, kind, origin)) = headers.functions.get(name) {
            return Some(CallDeclaration::Function(source, span, kind, origin));
        }
        let binding = headers.bindings.get(name)?;
        if !matches!(binding.ty, ScalarType::Callable { .. })
            || (receiver.is_some() && !binding.module_member)
        {
            return None;
        }
        Some(CallDeclaration::Binding(source, binding.span))
    }

    fn binding(&self, source: &SourceIdentity, name: &str) -> Option<(ByteSpan, &'a ScalarType)> {
        let binding = self.modules.get(source)?.bindings.get(name)?;
        Some((binding.span, binding.ty))
    }

    #[cfg(feature = "internal-checker")]
    fn prepare_callable_value(&self, declaration: SourceSpan, name: &str) -> PreparedCallableValue {
        let direct = self.modules.get(&declaration.source).and_then(|owner|
            owner.functions.get(name)).and_then(|&(span,kind,target)| {
                (span == declaration.range && matches!(kind,CallFunctionKind::Ordinary)).then_some(target)
            });
        self.has_callable_value_uses.set(true);
        PreparedCallableValue { declaration,direct }
    }

    fn value_token(&self, source: &SourceIdentity, name: &str) -> Option<ByteSpan> {
        self.modules.get(source)?.value_tokens.get(name).copied()
    }

    fn has_value(&self, source: &SourceIdentity, name: &str) -> bool {
        self.modules.get(source).is_some_and(|headers| {
            headers.bindings.contains_key(name) || headers.functions.contains_key(name)
        })
    }

    fn field(&self, ty: &ScalarType, name: &str) -> Option<&'a ScalarStructField> {
        let ScalarType::Struct(id) = ty else {
            return None;
        };
        resolved_struct_field(ty, name, std::slice::from_ref(*self.structs.get(id)?))
    }
}

#[cfg(test)]
pub(super) fn resolve_program_call_sites(
    program: &ScalarProgram,
) -> Result<ModuleCallSites, ReferenceAnalysisError> {
    resolve_program_call_sites_impl(program, false, PreparationOccurrenceTyping::default())
}

pub(super) fn resolve_program_call_sites_with_occurrences(
    program: &ScalarProgram,
    occurrence_typing: PreparationOccurrenceTyping,
) -> Result<ModuleCallSites, ReferenceAnalysisError> {
    resolve_program_call_sites_impl(program, true, occurrence_typing)
}

fn resolve_program_call_sites_impl(
    program: &ScalarProgram,
    select_executable_calls: bool,
    occurrence_typing: PreparationOccurrenceTyping,
) -> Result<ModuleCallSites, ReferenceAnalysisError> {
    let declarations = CallDeclarationIndex::new(&[CallResolutionModule::program(program)]);
    resolve_module_call_sites(
        &program.source,
        &program.items,
        &[],
        &declarations,
        program.resolved_assignment_outputs.as_map(),
        select_executable_calls,
        occurrence_typing,
    )
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct ModuleCallSites {
    functions: BTreeMap<usize, FunctionCallSites>,
    pub(super) initialization: ModuleInitializationRegion,
}

impl ModuleCallSites {
    pub(super) fn function_body(
        &self,
        item: usize,
        arm: Option<usize>,
    ) -> Option<&FunctionCallSites> {
        let function = self.functions.get(&item)?;
        match arm {
            Some(arm) => function.arms.get(arm),
            None => Some(function),
        }
    }

    pub(super) fn functions_in_item_order(&self) -> impl Iterator<Item = &FunctionCallSites> {
        self.functions.values()
    }
}

#[cfg(test)]
impl ModuleCallSites {
    pub(super) fn function(&self, item: usize) -> &FunctionCallSites {
        &self.functions[&item]
    }

    pub(super) fn function_mut(&mut self, item: usize) -> &mut FunctionCallSites {
        self.functions
            .get_mut(&item)
            .expect("actual test function item ordinal")
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct OccurrenceOrdinal(pub(super) usize);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct BlockOrdinal(pub(super) usize);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum OccurrenceParent {
    Expression(OccurrenceOrdinal),
    Place(OccurrenceOrdinal),
    Block(BlockOrdinal),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum OccurrenceEdge {
    CallArgument(usize),
    BinaryLeft,
    BinaryRight,
    UnaryOperand,
    ValueFieldReceiver,
    Condition,
    ThenBranch,
    ElseBranch,
    BlockBody,
    AggregateField(usize),
    AggregateElement(usize),
    ExpressionPlace,
    PlaceBase,
    PlaceIndex,
    DereferencePointer,
    BindingRoot { item: usize, output: usize },
    BindingAllocationLength { item: usize, position: usize },
    QueryAllocationPlaceholder { item: usize, output: usize },
    ExpressionItem { item: usize },
    FinalOutput { item: usize, output: usize },
    AssignmentRhs { item: usize, output: usize },
    AssignmentDestination { item: usize, destination: usize },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum OccurrenceNode {
    Expression(OccurrenceOrdinal),
    Place(OccurrenceOrdinal),
    Block(BlockOrdinal),
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct PreparedCallableValue {
    pub(super) declaration: SourceSpan,
    // An ordinary declaration, rather than a callable binding or an
    // unresolved generic/overload value. This is not an activation.
    pub(super) direct: Option<(usize,usize)>,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum ModuleStorageRole {
    Read,
    Argument { call: OccurrenceOrdinal, slot: usize },
    Project,
    Address,
    Replace,
    CallableReceiver,
}

impl ModuleStorageRole {
    fn value(parent: OccurrenceParent, edge: OccurrenceEdge) -> Self {
        match (parent, edge) {
            (OccurrenceParent::Expression(call), OccurrenceEdge::CallArgument(slot)) =>
                Self::Argument { call, slot },
            _ => Self::Read,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct ModuleStorageInstall {
    pub(super) storage: SourceSpan,
    pub(super) producer: OccurrenceOrdinal,
    pub(super) consumer: Option<OccurrenceOrdinal>,
}

#[cfg(any(test, feature = "internal-checker"))]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct CheckerIntegerCallOrigin {
    pub(super) binding: ReferenceBindingId,
    pub(super) call: OccurrenceOrdinal,
    pub(super) arguments: CheckerIntegerCallArguments,
}

/// All ordered lexical destinations of one checked call. The walker
/// validates structure and identity here; the symbolic continuation owns
/// reachability, the joint returned row, and publication.
#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct CheckerIntegerCallGroup {
    pub(super) assignment: bool,
    pub(super) bindings: Vec<(ReferenceBindingId, ScalarType)>,
    pub(super) call: OccurrenceOrdinal,
    pub(super) arguments: CheckerIntegerCallArguments,
}

#[cfg(any(test, feature = "internal-checker"))]
type CheckerIntegerArgumentSite = (OccurrenceOrdinal, CheckerIntegerCallArgument);

#[cfg(any(test, feature = "internal-checker"))]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum CheckerIntegerCallArguments {
    #[cfg(feature = "internal-checker")]
    Nullary,
    Single(CheckerIntegerArgumentSite),
    Pair(Box<[CheckerIntegerArgumentSite; 2]>),
    #[cfg(feature = "internal-checker")]
    Wide(Box<[CheckerIntegerArgumentSite]>),
}

#[cfg(any(test, feature = "internal-checker"))]
impl CheckerIntegerCallArguments {
    pub(super) fn as_slice(&self) -> &[CheckerIntegerArgumentSite] {
        match self {
            #[cfg(feature = "internal-checker")]
            Self::Nullary => &[],
            Self::Single(site) => std::slice::from_ref(site),
            Self::Pair(sites) => sites.as_ref(),
            #[cfg(feature = "internal-checker")]
            Self::Wide(sites) => sites.as_ref(),
        }
    }
}

#[cfg(any(test, feature = "internal-checker"))]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum CheckerIntegerCallArgument {
    Literal(BigInt),
    PlainName,
    ContextualValue,
    #[cfg(feature = "internal-checker")]
    RankedSelfDescent,
    #[cfg(feature = "internal-checker")]
    AffineLexical { source: OccurrenceOrdinal, steps: Box<[(bool, BigInt)]> },
    #[cfg(feature = "internal-checker")]
    ExactBoolean(Option<bool>),
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CheckerLocalIntegerArray {
    pub(super) element: ScalarType,
    pub(super) extent: Option<u64>,
    pub(super) initializer: Option<OccurrenceOrdinal>,
    pub(super) cells: BTreeMap<usize, ReferenceBindingId>,
    pub(super) observed_cells: BTreeMap<usize, [ReferenceBindingId; 2]>,
    pub(super) uses_sparse_cells: bool,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CheckerLocalIntegerCellUse {
    pub(super) owner: ReferenceBindingId,
    pub(super) index: CheckerLocalIntegerIndex,
    pub(super) use_site: OccurrenceOrdinal,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum CheckerLocalIntegerIndex {
    Constant(usize),
    RetainedLexical(ReferenceBindingId),
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq)]
pub(super) struct CheckerOrdinaryScalarLocal {
    pub(super) binding: ReferenceBindingId,
    pub(super) source: OccurrenceOrdinal,
    pub(super) kind: CheckerOrdinaryScalarLocalKind,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq)]
pub(super) enum CheckerOrdinaryScalarLocalKind {
    Copy,
    SnapshotRead { shape: std::rc::Rc<super::checker_directive::CheckerSnapshotShape>, index: CheckerSnapshotReadIndex },
    Conditional,
    EnumMatch { transfer: super::runtime_enum_match::MatchTransfer<ReferenceBindingId>, qualified_prefix: bool },
    BoolLiteral(bool),
    BoolComparison(CheckerOrdinaryIntegerComparison),
    BoolCall(OccurrenceOrdinal),
    Arithmetic { operator: BinaryOperator, operands: [CheckerOrdinaryIntegerOperand; 2] },
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq)]
pub(super) enum CheckerSnapshotReadIndex {
    Leaf(usize),
    ArrayPath(Box<[CheckerSnapshotArrayStep]>),
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct CheckerSnapshotArrayStep {
    pub(super) length: usize,
    pub(super) offset: CheckerSnapshotArrayOffset,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum CheckerSnapshotArrayOffset {
    Literal(usize),
    Lexical(OccurrenceOrdinal),
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq)]
pub(super) enum CheckerOrdinaryIntegerOperand {
    Literal(BigInt),
    Lexical(OccurrenceOrdinal),
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq)]
pub(super) enum CheckerExactIntegerStep {
    Literal(BigInt),
    Local(OccurrenceOrdinal),
    Negate,
    Apply(BinaryOperator),
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq)]
pub(super) struct CheckerOrdinaryIntegerComparison {
    pub(super) operands: [ReferenceBindingId; 2],
    pub(super) ty: ScalarType,
    pub(super) relation: super::symbolic_integer::IntegerRelation,
    pub(super) contextual: bool,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq)]
pub(super) enum CheckerPreparedIntegerOperand {
    Literal(BigInt),
    Binding(ReferenceBindingId),
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq)]
pub(super) struct CheckerPreparedDifferenceComparison {
    pub(super) lhs: ReferenceBindingId,
    pub(super) rhs: [CheckerPreparedIntegerOperand; 2],
    pub(super) ty: ScalarType,
    pub(super) relation: super::symbolic_integer::IntegerRelation,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq)]
pub(super) enum CheckerOrdinaryBoolean {
    Constant(bool),
    Binding(ReferenceBindingId),
    ContextualBinding(ReferenceBindingId),
    Call(OccurrenceOrdinal),
    Integer(super::checker_flow::IntegerPredicate),
    Lexical(CheckerOrdinaryIntegerComparison),
    Difference(Box<CheckerPreparedDifferenceComparison>),
    PureFloatThreshold { input: ReferenceBindingId, ty: ScalarType },
    And(Box<[Self; 2]>),
    Or(Box<[Self; 2]>),
    Not(Box<Self>),
    // A well-typed but unsupported expression is harmless if short-circuited.
    Opaque,
}

#[cfg(feature = "internal-checker")]
impl CheckerOrdinaryBoolean {
    fn call_guard_shape(&self) -> (bool, usize) {
        let mut calls = false;
        let mut nodes = 0;
        let mut pending = vec![self];
        while let Some(node) = pending.pop() {
            nodes += 1;
            match node {
                Self::Call(_) => calls = true,
                Self::Not(child) => pending.push(child),
                Self::And(children) | Self::Or(children) => pending.extend(children.iter()),
                _ => {},
            }
        }
        (calls, nodes)
    }
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq)]
pub(super) enum CheckerDirectiveCallOperand {
    Literal(BigInt),
    Lexical(ReferenceBindingId),
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq)]
pub(super) struct CheckerOrdinaryDirectiveCall {
    pub(super) target: (usize, usize),
    pub(super) source: SourceIdentity,
    pub(super) declaration: ByteSpan,
    pub(super) operands: Box<[CheckerDirectiveCallOperand]>,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq)]
pub(super) struct CheckerCompletedReturnComparison {
    pub(super) saved: ReferenceBindingId,
    pub(super) call: CheckerOrdinaryDirectiveCall,
    pub(super) signature: CheckedCallSignature,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq)]
pub(super) struct CheckerContextualCounterUpdate {
    pub(super) rhs: OccurrenceOrdinal,
    pub(super) operator: BinaryOperator,
    pub(super) amount: CheckerContextualCounterOperand,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq)]
pub(super) enum CheckerContextualCounterOperand {
    Literal(BigInt),
    Lexical(ReferenceBindingId),
}

/// A typed fixed-array return producer, either constructed at the return
/// point or referring to the ordinary captures of an immutable local copy.
#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq)]
pub(super) enum CheckerArrayReturn {
    Constructor(super::checker_directive::CheckerSnapshotShape),
    Local { constructor: (BlockOrdinal, usize) },
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct OccurrenceStructure {
    pub(super) root: BlockOrdinal,
    pub(super) blocks: Vec<BlockRegion>,
    pub(super) edges: HashMap<(OccurrenceParent, OccurrenceEdge), OccurrenceNode>,
    pub(super) checked_types: CheckedOccurrenceTypes,
    pub(super) checked_access: HashMap<OccurrenceOrdinal, CheckedAccessKind>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_contextual_declarations: HashSet<(BlockOrdinal, usize)>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_contextual_counter_updates: HashMap<(BlockOrdinal, usize), CheckerContextualCounterUpdate>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_has_bool_contextual_declaration: bool,
    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) checker_contextual_occurrences: HashSet<OccurrenceOrdinal>,
    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) checker_directives: HashMap<OccurrenceOrdinal, super::checker_directive::PreparedCheckerDirective>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_has_nonexact_require: bool,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_has_simple_narrow: bool,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_has_nonsimple_directive: bool,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_has_unsupported_ordinary_require: bool,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_has_exact_boolean_narrow: bool,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_has_unsupported_boolean_narrow_body: bool,
    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) checker_branches: HashMap<OccurrenceOrdinal, super::checker_flow::CheckerPredicate>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_simple_bool_values: HashMap<OccurrenceOrdinal, super::checker_flow::CheckerPredicate>,
    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) checker_integer_literals: HashMap<OccurrenceOrdinal, BigInt>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_module_integer_comparisons: HashMap<OccurrenceOrdinal, (OccurrenceOrdinal, BinaryOperator, BigInt)>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_module_integer_comparison_locals: HashMap<(BlockOrdinal, usize), ReferenceBindingId>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_literal_float_outputs: HashSet<OccurrenceOrdinal>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_integer_final_operations: HashMap<OccurrenceOrdinal, (BinaryOperator, [OccurrenceOrdinal; 2])>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_integer_assignment_operations: HashMap<OccurrenceOrdinal, (BinaryOperator, [OccurrenceOrdinal; 2])>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_exact_integer_values: HashMap<OccurrenceOrdinal, Vec<CheckerExactIntegerStep>>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_integer_call_subtractions: HashMap<OccurrenceOrdinal, (OccurrenceOrdinal, BigInt)>,
    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) checker_direct_targets: HashMap<OccurrenceOrdinal, (usize, usize)>,
    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) checker_integer_locals: HashMap<(BlockOrdinal, usize), ReferenceBindingId>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_runtime_array_lengths: HashMap<(BlockOrdinal, usize), (ReferenceBindingId, OccurrenceOrdinal)>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_runtime_array_affine_lengths: HashMap<OccurrenceOrdinal, CheckerIntegerCallArgument>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_runtime_array_captures: HashMap<ReferenceBindingId, ReferenceBindingId>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_ordinary_directive_calls: HashMap<OccurrenceOrdinal, CheckerOrdinaryDirectiveCall>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_completed_return_comparisons: HashMap<OccurrenceOrdinal, CheckerCompletedReturnComparison>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_ordinary_call_guards: HashMap<OccurrenceOrdinal, usize>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_ordinary_booleans: HashMap<OccurrenceOrdinal, CheckerOrdinaryBoolean>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_ordinary_integer_comparisons: HashMap<OccurrenceOrdinal, CheckerOrdinaryIntegerComparison>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_ordinary_call_integer_literals: HashMap<OccurrenceOrdinal, BigInt>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_ordinary_literal_atoms: HashMap<OccurrenceOrdinal, BigInt>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_snapshot_locals: HashMap<(BlockOrdinal, usize), std::rc::Rc<super::checker_directive::CheckerSnapshotShape>>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_selected_snapshots: HashSet<(BlockOrdinal, usize)>,
    #[cfg(feature = "internal-checker")]
    checker_snapshot_bindings: HashMap<(ByteSpan, ByteSpan), (BlockOrdinal, usize)>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_snapshot_copies: HashMap<(BlockOrdinal, usize), CheckerSnapshotCopy>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_local_integer_arrays: HashMap<ReferenceBindingId, CheckerLocalIntegerArray>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_local_integer_array_roots: HashMap<(BlockOrdinal,usize), ReferenceBindingId>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_local_integer_array_reads: HashMap<(BlockOrdinal,usize), CheckerLocalIntegerCellUse>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_local_integer_array_writes: HashMap<(BlockOrdinal,usize), (CheckerLocalIntegerCellUse, OccurrenceOrdinal)>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_array_returns: HashMap<OccurrenceOrdinal, CheckerArrayReturn>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_ordinary_scalar_locals: HashMap<(BlockOrdinal, usize), CheckerOrdinaryScalarLocal>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_initializer_integer_tapes: HashMap<OccurrenceOrdinal, Vec<super::checker_directive::StartupIntegerStep>>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_has_extended_scalar_local: bool,
    #[cfg(feature = "internal-checker")]
    checker_has_authored_match_history: bool,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_has_affine_scalar_local: bool,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_has_exact_nested_integer_local: bool,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_has_finite_scalar_local: bool,
    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) checker_contextual_read_locals: HashMap<(BlockOrdinal, usize), ReferenceBindingId>,
    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) checker_integer_call_locals: HashMap<(BlockOrdinal, usize), CheckerIntegerCallOrigin>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_integer_call_groups: HashMap<(BlockOrdinal, usize), CheckerIntegerCallGroup>,
    pub(super) literal_fields: HashMap<OccurrenceOrdinal, ScalarStructFieldId>,
    pub(super) value_fields: HashMap<OccurrenceOrdinal, ScalarStructFieldId>,
    #[cfg(feature = "internal-checker")]
    pub(super) projected_place_fields: HashMap<OccurrenceOrdinal, ScalarStructFieldId>,
    #[cfg(feature = "internal-checker")]
    pub(super) prepared_range_binary: HashMap<OccurrenceOrdinal, (OccurrenceOrdinal, BinaryOperator, OccurrenceOrdinal)>,
    #[cfg(feature = "internal-checker")]
    pub(super) prepared_machine_integer_binary: HashMap<OccurrenceOrdinal, (OccurrenceOrdinal, BinaryOperator, OccurrenceOrdinal)>,
    #[cfg(feature = "internal-checker")]
    pub(super) prepared_range_literals: HashMap<OccurrenceOrdinal, BigInt>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_raw_addresses: HashSet<OccurrenceOrdinal>,
    #[cfg(feature = "internal-checker")]
    pub(super) observed_bool_literals: HashMap<OccurrenceOrdinal, bool>,
    #[cfg(feature = "internal-checker")]
    pub(super) observed_enum_tags: HashMap<OccurrenceOrdinal, (super::ScalarEnumId,u32)>,
    pub(super) observed_enum_comparisons: HashMap<OccurrenceOrdinal, (OccurrenceOrdinal,BinaryOperator,OccurrenceOrdinal)>,
    pub(super) observed_integer_negations: HashMap<OccurrenceOrdinal, OccurrenceOrdinal>,
    #[cfg(feature = "internal-checker")]
    pub(super) observed_f32_negations: HashMap<OccurrenceOrdinal, OccurrenceOrdinal>,
    pub(super) observed_bool_negations: HashMap<OccurrenceOrdinal, OccurrenceOrdinal>,
    #[cfg(feature = "internal-checker")]
    pub(super) observed_f64_literals: HashMap<OccurrenceOrdinal,u64>,
    #[cfg(feature = "internal-checker")]
    pub(super) observed_f64_binary: HashMap<OccurrenceOrdinal,(OccurrenceOrdinal,BinaryOperator,OccurrenceOrdinal)>,
    #[cfg(feature = "internal-checker")]
    pub(super) observed_f64_negations: HashMap<OccurrenceOrdinal,OccurrenceOrdinal>,
    #[cfg(feature = "internal-checker")]
    pub(super) projected_f32_literals: HashMap<OccurrenceOrdinal, u32>,
    #[cfg(feature = "internal-checker")]
    pub(super) projected_f32_comparisons: HashMap<OccurrenceOrdinal, (OccurrenceOrdinal, BinaryOperator, OccurrenceOrdinal)>,
    #[cfg(feature = "internal-checker")]
    pub(super) projected_f32_math: HashMap<OccurrenceOrdinal, (OccurrenceOrdinal, BinaryOperator, OccurrenceOrdinal)>,
    #[cfg(feature = "internal-checker")]
    pub(super) projected_integer_locals: HashMap<(BlockOrdinal, usize), ReferenceBindingId>,
    #[cfg(feature = "internal-checker")]
    pub(super) projected_f32_locals: HashMap<(BlockOrdinal, usize), ReferenceBindingId>,
    #[cfg(feature = "internal-checker")]
    pub(super) observed_f64_locals: HashMap<(BlockOrdinal, usize), ReferenceBindingId>,
    #[cfg(feature = "internal-checker")]
    pub(super) projected_struct_literals: HashMap<OccurrenceOrdinal, usize>,
    #[cfg(feature = "internal-checker")]
    pub(super) prepared_callable_value_uses: HashMap<OccurrenceOrdinal, PreparedCallableValue>,
    pub(super) module_storage_uses: HashMap<SourceSpan, Vec<(OccurrenceOrdinal, ModuleStorageRole)>>,
    pub(super) module_storage_installs: BTreeMap<usize, ModuleStorageInstall>,
    pub(super) initializer_static_utf8: HashSet<OccurrenceOrdinal>,
    pub(super) initializer_immediate: HashMap<OccurrenceOrdinal, OccurrenceOrdinal>,
    pub(super) resolved_namespace_places: HashMap<OccurrenceOrdinal, SourceIdentity>,
    pub(super) folded_expressions: HashMap<OccurrenceOrdinal, FoldedOccurrence>,
    pub(super) synthetic_expressions: HashMap<OccurrenceOrdinal, SyntheticOccurrence>,
    pub(super) conditional_output_projections:
        HashMap<OccurrenceOrdinal, ConditionalOutputProjection>,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct CheckerSnapshotCopy {
    source: (BlockOrdinal, usize),
    constructor: (BlockOrdinal, usize),
}

impl OccurrenceStructure {
    #[cfg(feature = "internal-checker")]
    fn snapshot_key(&self, names: &BTreeMap<String, WalkBinding>, lexical: &str) -> Option<(BlockOrdinal, usize)> {
        let declaration = names.get(lexical).filter(|slot| !slot.introduced_by_assignment && lexical != "null")?;
        self.checker_snapshot_bindings.get(&(declaration.declaration_span, declaration.block_span)).copied()
    }

    #[cfg(feature = "internal-checker")]
    fn resolve_snapshot_projection(
        &mut self, selection: &mut super::checker_directive::CheckerStateSelection, ty: &ScalarType,
        names: &BTreeMap<String, WalkBinding>, types: &BTreeMap<String, ScalarType>,
    ) {
        use super::checker_directive::{CheckerAggregateProjection as Projection, CheckerSnapshotNode as Node, CheckerStateSelection};
        let CheckerStateSelection::LexicalProjection { receiver, component } = selection else { return; };
        let Some(receiver_ty) = types.get(receiver.as_ref()) else { return; };
        let same_receiver = match (&*component, receiver_ty) {
            (Projection::Nominal { owner, .. }, ScalarType::Struct(id)) => id == owner.as_ref(),
            (Projection::FixedArray { length, .. }, ScalarType::Array { length: actual, element, .. }) =>
                *length == *actual && element.as_ref() == ty,
            _ => false,
        };
        if !same_receiver { return; }
        let Some(key) = self.snapshot_key(names, receiver) else { return; };
        if let Some((shape, leaf)) = match &*component {
            Projection::Nominal { field, .. } => self.select_nominal_snapshot_leaf(key, *field, ty),
            Projection::FixedArray { length, index } => self.select_snapshot_leaf(key, ty, |root| {
                let Node::Array(elements) = root else { return None; };
                (u64::try_from(elements.len()).ok()? == *length).then(|| elements.get(*index)).flatten()
            }),
        } {
            *selection = CheckerStateSelection::AggregateLeaf { shape, leaf };
        }
    }

    #[cfg(feature = "internal-checker")]
    fn select_nominal_snapshot_leaf(
        &mut self, key: (BlockOrdinal, usize), field: usize, ty: &ScalarType,
    ) -> Option<(std::rc::Rc<super::checker_directive::CheckerSnapshotShape>, usize)> {
        use super::checker_directive::CheckerSnapshotNode;
        self.select_snapshot_leaf(key, ty, |root| {
            let CheckerSnapshotNode::Nominal { fields, .. } = root else { return None; };
            Some(&fields.get(field)?.1)
        })
    }

    #[cfg(feature = "internal-checker")]
    fn select_snapshot_leaf(
        &mut self, key: (BlockOrdinal, usize), ty: &ScalarType,
        slot: impl FnOnce(&super::checker_directive::CheckerSnapshotNode)
            -> Option<&super::checker_directive::CheckerSnapshotNode>,
    ) -> Option<(std::rc::Rc<super::checker_directive::CheckerSnapshotShape>, usize)> {
        self.select_snapshot(key, |shape| {
            let super::checker_directive::CheckerSnapshotNode::Leaf(leaf) = slot(&shape.root)? else { return None; };
            (shape.leaves.get(*leaf)?.ty == *ty).then_some(*leaf)
        })
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn selected_snapshot_shape(
        &self, key: (BlockOrdinal, usize),
    ) -> Option<&std::rc::Rc<super::checker_directive::CheckerSnapshotShape>> {
        let constructor = self.checker_snapshot_copies.get(&key).map_or(key, |copy| copy.constructor);
        self.checker_snapshot_locals.get(&constructor)
    }

    #[cfg(feature = "internal-checker")]
    fn select_snapshot<T>(
        &mut self, mut key: (BlockOrdinal, usize),
        admit: impl FnOnce(&super::checker_directive::CheckerSnapshotShape) -> Option<T>,
    ) -> Option<(std::rc::Rc<super::checker_directive::CheckerSnapshotShape>, T)> {
        // Each new copy edge becomes demanded once. A shared ancestry need
        // not be walked again for each file/path that selects the same value.
        let shape = self.selected_snapshot_shape(key)?;
        let selected = admit(shape)?;
        let shape = shape.clone();
        self.checker_has_extended_scalar_local |= shape.has_affine_leaf;
        while self.checker_selected_snapshots.insert(key) {
            let Some(copy) = self.checker_snapshot_copies.get(&key) else { break; };
            key = copy.source;
        }
        Some((shape, selected))
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn prepared_exact_integer_binary(&self, at:OccurrenceOrdinal)
        -> Option<&(OccurrenceOrdinal,BinaryOperator,OccurrenceOrdinal)>
    {
        self.prepared_range_binary.get(&at).filter(|(_,op,_)|
            matches!(op,BinaryOperator::Add|BinaryOperator::Subtract|BinaryOperator::Multiply
                |BinaryOperator::Divide|BinaryOperator::Remainder))
            .or_else(|| self.prepared_machine_integer_binary.get(&at).filter(|(_,op,_)|
                *op!=BinaryOperator::WrappingAdd))
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn has_ordinary_integer_operations(&self) -> bool {
        !self.checker_ordinary_scalar_locals.is_empty() || self.checker_has_exact_nested_integer_local
            || !self.checker_selected_snapshots.is_empty() || self.has_ordinary_predicates()
            || self.has_ordinary_contextual_places() || self.checker_has_bool_contextual_declaration
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn has_ordinary_contextual_places(&self) -> bool {
        !self.checker_contextual_declarations.is_empty()
            || !self.checker_contextual_occurrences.is_empty() || !self.checker_contextual_read_locals.is_empty()
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn has_ordinary_predicates(&self) -> bool {
        !self.checker_ordinary_integer_comparisons.is_empty() || !self.checker_ordinary_booleans.is_empty()
            || !self.checker_ordinary_directive_calls.is_empty()
    }

    fn new(span: ByteSpan) -> Self {
        Self {
            root: BlockOrdinal(0),
            blocks: vec![BlockRegion::new(span, Vec::new(), false)],
            edges: HashMap::new(),
            checked_types: CheckedOccurrenceTypes::default(),
            checked_access: HashMap::new(),
            #[cfg(any(test, feature = "internal-checker"))]
            checker_contextual_occurrences: HashSet::new(),
            #[cfg(feature = "internal-checker")]
            checker_contextual_declarations: HashSet::new(),
            #[cfg(feature = "internal-checker")]
            checker_contextual_counter_updates: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_has_bool_contextual_declaration: false,
            #[cfg(any(test, feature = "internal-checker"))]
            checker_directives: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_has_nonexact_require: false,
            #[cfg(feature = "internal-checker")]
            checker_has_simple_narrow: false,
            #[cfg(feature = "internal-checker")]
            checker_has_nonsimple_directive: false,
            #[cfg(feature = "internal-checker")]
            checker_has_unsupported_ordinary_require: false,
            #[cfg(feature = "internal-checker")]
            checker_has_exact_boolean_narrow: false,
            #[cfg(feature = "internal-checker")]
            checker_has_unsupported_boolean_narrow_body: false,
            #[cfg(any(test, feature = "internal-checker"))]
            checker_branches: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_simple_bool_values: HashMap::new(),
            #[cfg(any(test, feature = "internal-checker"))]
            checker_integer_literals: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_module_integer_comparisons: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_module_integer_comparison_locals: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_literal_float_outputs: HashSet::new(),
            #[cfg(feature = "internal-checker")]
            checker_integer_final_operations: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_integer_assignment_operations: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_exact_integer_values: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_integer_call_subtractions: HashMap::new(),
            #[cfg(any(test, feature = "internal-checker"))]
            checker_direct_targets: HashMap::new(),
            #[cfg(any(test, feature = "internal-checker"))]
            checker_integer_locals: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_runtime_array_lengths: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_runtime_array_affine_lengths: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_runtime_array_captures: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_snapshot_locals: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_selected_snapshots: HashSet::new(),
            #[cfg(feature = "internal-checker")]
            checker_snapshot_bindings: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_snapshot_copies: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_local_integer_arrays: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_local_integer_array_roots: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_local_integer_array_reads: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_local_integer_array_writes: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_array_returns: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_ordinary_scalar_locals: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_initializer_integer_tapes: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_has_extended_scalar_local: false,
            #[cfg(feature = "internal-checker")]
            checker_has_authored_match_history: false,
            #[cfg(feature = "internal-checker")]
            checker_has_affine_scalar_local: false,
            #[cfg(feature = "internal-checker")]
            checker_has_exact_nested_integer_local: false,
            #[cfg(feature = "internal-checker")]
            checker_has_finite_scalar_local: false,
            #[cfg(feature = "internal-checker")]
            checker_ordinary_literal_atoms: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_ordinary_call_integer_literals: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_ordinary_integer_comparisons: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_ordinary_booleans: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_ordinary_call_guards: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_ordinary_directive_calls: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_completed_return_comparisons: HashMap::new(),
            #[cfg(any(test, feature = "internal-checker"))]
            checker_contextual_read_locals: HashMap::new(),
            #[cfg(any(test, feature = "internal-checker"))]
            checker_integer_call_locals: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_integer_call_groups: HashMap::new(),
            literal_fields: HashMap::new(),
            value_fields: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            projected_place_fields: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            prepared_range_binary: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            prepared_machine_integer_binary: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            prepared_range_literals: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            checker_raw_addresses: HashSet::new(),
            #[cfg(feature = "internal-checker")]
            observed_bool_literals: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            observed_enum_tags: HashMap::new(),
            observed_enum_comparisons: HashMap::new(),
            observed_integer_negations: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            observed_f32_negations: HashMap::new(),
            observed_bool_negations: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            observed_f64_literals: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            observed_f64_binary: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            observed_f64_negations: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            projected_f32_literals: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            projected_f32_comparisons: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            projected_f32_math: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            projected_integer_locals: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            projected_f32_locals: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            observed_f64_locals: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            projected_struct_literals: HashMap::new(),
            #[cfg(feature = "internal-checker")]
            prepared_callable_value_uses: HashMap::new(),
            module_storage_uses: HashMap::new(),
            module_storage_installs: BTreeMap::new(),
            initializer_static_utf8: HashSet::new(),
            initializer_immediate: HashMap::new(),
            resolved_namespace_places: HashMap::new(),
            folded_expressions: HashMap::new(),
            synthetic_expressions: HashMap::new(),
            conditional_output_projections: HashMap::new(),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum OccurrenceRole {
    Expression,
    Place,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct OccurrenceMetadata {
    pub(super) role: OccurrenceRole,
    pub(super) span: ByteSpan,
    pub(super) requires_plain_name: bool,
    pub(super) requires_direct_destination: bool,
    #[cfg(feature = "internal-checker")]
    pub(super) requires_initializer_qualified_destination: bool,
    pub(super) requires_named_place_root: bool,
    pub(super) initializer_member: InitializerMemberRequirement,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum InitializerMemberRequirement {
    NotRequired,
    Token(ByteSpan),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct CallOccurrence {
    pub(super) ordinal: OccurrenceOrdinal,
    pub(super) site: usize,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct ParameterSlot {
    pub(super) ordinal: usize,
    pub(super) name: String,
    pub(super) span: ByteSpan,
    pub(super) ty: ScalarType,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct DeclaredResultSlot {
    pub(super) ordinal: usize,
    pub(super) span: ByteSpan,
    pub(super) ty: ScalarType,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct RootOutputType {
    pub(super) output: usize,
    pub(super) ty: ScalarType,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct CallableBoundary {
    pub(super) parameters: Vec<ParameterSlot>,
    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) checker_parameter_bindings: Option<Vec<ReferenceBindingId>>,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_group_entry_captures: Vec<(usize, ReferenceBindingId)>,
    pub(super) results: Vec<DeclaredResultSlot>,
    pub(super) root_outputs: Vec<RootOutputType>,
    pub(super) generics: Vec<ScalarGenericParameter>,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum PlainNameIdentity {
    Lexical(ReferenceBindingId),
    ModuleValue(SourceSpan),
    Null,
}

#[derive(Clone, Debug, PartialEq)]
enum PlainNameFacts {
    Raw,
    Prepared(HashMap<OccurrenceOrdinal, PlainNameIdentity>),
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum NamedPlaceRootIdentity {
    Lexical(ReferenceBindingId),
    ModuleValue(SourceSpan),
}

#[derive(Clone, Debug, PartialEq)]
enum NamedPlaceRootFacts {
    Raw,
    Prepared(HashMap<OccurrenceOrdinal, NamedPlaceRootIdentity>),
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum DirectDestinationIdentity {
    Existing(ReferenceBindingId),
    Module(SourceSpan),
    Introduce {
        binding: ReferenceBindingId,
        name: String,
    },
}

#[derive(Clone, Debug, PartialEq)]
enum DirectDestinationFacts {
    Raw,
    Prepared(HashMap<OccurrenceOrdinal, DirectDestinationIdentity>),
}

#[derive(Clone, Debug, PartialEq)]
enum PreparedMemberIdentity {
    Lexical {
        binding: ReferenceBindingId,
        field: ScalarStructFieldId,
    },
    ModuleDirect { declaration: SourceSpan, field: ScalarStructFieldId },
    Other,
}

#[derive(Clone, Debug, PartialEq)]
enum MemberFacts {
    Raw,
    Prepared(HashMap<OccurrenceOrdinal, PreparedMemberIdentity>),
}

/// One actual call at the end of a frame consisting only of immutable
/// by-value copies of its two formals. This describes the caller's
/// operands, not the identity of any function passed into it.
#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum PreparedCallbackRelay {
    Invoke(OccurrenceOrdinal),
    Forward(OccurrenceOrdinal),
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct FunctionCallSites {
    pub(super) boundary: CallableBoundary,
    #[cfg(feature = "internal-checker")]
    pub(super) checker_callback_relay: Option<PreparedCallbackRelay>,
    #[cfg(any(test, feature = "internal-checker"))]
    contextual_owner: (ByteSpan, ByteSpan),
    #[cfg(any(test, feature = "internal-checker"))]
    contextual_formal: Option<(ReferenceBindingId, ScalarType, std::rc::Rc<str>)>,
    #[cfg(any(test, feature = "internal-checker"))]
    contextual_calls: Option<Box<HashMap<OccurrenceOrdinal, ContextualCallPlace>>>,
    pub(super) sites: Vec<ResolvedCallSite>,
    pub(super) arms: Vec<FunctionCallSites>,
    pub(super) occurrences: Vec<OccurrenceMetadata>,
    pub(super) call_occurrences: Vec<CallOccurrence>,
    declared_unsafe_calls: BTreeSet<usize>,
    pub(super) callable_escapes: HashSet<SourceSpan>,
    overload_reservation_sites: Vec<CallOccurrence>,
    pub(super) self_tail_candidates: Vec<OccurrenceOrdinal>,
    pub(super) allocation_length_calls: Vec<OccurrenceOrdinal>,
    pub(super) allocation_length_call_targets: HashMap<OccurrenceOrdinal, ResolvedCallTarget>,
    pub(super) checked_call_signatures: HashMap<OccurrenceOrdinal, CheckedCallSignature>,
    plain_names: PlainNameFacts,
    named_place_roots: NamedPlaceRootFacts,
    direct_destinations: DirectDestinationFacts,
    members: MemberFacts,
    query_allocation_outputs: HashMap<(BlockOrdinal, usize), BindingOutputs>,
    pub(super) structure: OccurrenceStructure,
    pub(super) assignments: HashMap<(BlockOrdinal, usize), AssignmentGroup>,
    pub(super) conditionals: HashMap<OccurrenceOrdinal, ConditionalRegion>,
    pub(super) short_circuits: HashMap<OccurrenceOrdinal, ShortCircuitRegion>,
}

#[cfg(any(test, feature = "internal-checker"))]
#[derive(Clone, Debug, PartialEq)]
struct ContextualCallPlace {
    target: ResolvedCallTarget,
    binding: ReferenceBindingId,
    ty: ScalarType,
}

/// Operands recorded by the canonical typed place walk. The base is the
/// actual place in the caller frame, never an extent independently re-read
/// from another array. The source contract, not this shape, gives meaning
/// to the bounds and null requirements.
#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CheckedAccessOperands {
    FixedIndex { base: OccurrenceOrdinal, index: OccurrenceOrdinal, extent: u64 },
    RuntimeIndex { base: OccurrenceOrdinal, index: OccurrenceOrdinal },
    NonNull { pointer: OccurrenceOrdinal },
}

/// Structural access candidate, not evidence that any check can be omitted.
#[derive(Debug, PartialEq)]
pub(crate) struct FixedIndexReadShape<'a> {
    pub(crate) read: OccurrenceOrdinal,
    pub(crate) place: OccurrenceOrdinal,
    pub(crate) base: OccurrenceOrdinal,
    pub(crate) index: OccurrenceOrdinal,
    pub(crate) base_binding: &'a ReferenceBindingId,
    pub(crate) index_binding: &'a ReferenceBindingId,
    pub(crate) result: &'a ScalarType,
    pub(crate) extent: usize,
}

/// Shape only: the checked-reference type does not establish non-null,
/// liveness, a safe checked-helper match, or permission to omit any guard.
#[derive(Debug, PartialEq)]
pub(crate) struct SharedCheckedReadShape<'a> {
    pub(crate) read: OccurrenceOrdinal,
    pub(crate) place: OccurrenceOrdinal,
    pub(crate) pointer: OccurrenceOrdinal,
    pub(crate) binding: &'a ReferenceBindingId,
    pub(crate) result: &'a ScalarType,
}

#[cfg(feature = "internal-checker")]
pub(super) enum PreparedArrayExtent<'a> {
    Fixed(u64),
    Runtime(&'a ReferenceBindingId),
}

impl FunctionCallSites {
    #[cfg(feature = "internal-checker")]
    pub(super) fn array_extent_operand(&self, call: OccurrenceOrdinal) -> Option<PreparedArrayExtent<'_>> {
        if !matches!(self.resolved_call_site(call)?.target,
            ResolvedCallTarget::Core(CoreOperationId::ArrayLen))
            || self.structure.checked_types.expressions.get(&call)? != &ScalarType::U64
        { return None; }
        let edges = &self.structure.edges;
        let OccurrenceNode::Expression(argument) = *edges.get(&(
            OccurrenceParent::Expression(call), OccurrenceEdge::CallArgument(0)))?
        else { return None; };
        let ScalarType::CheckedReference { inner, .. } = self.structure.checked_types.expressions.get(&argument)?
        else { return None; };
        let OccurrenceNode::Place(base) = *edges.get(&(
            OccurrenceParent::Expression(argument), OccurrenceEdge::ExpressionPlace))?
        else { return None; };
        if self.structure.checked_types.places.get(&base)? != inner.as_ref() { return None; }
        let NamedPlaceRootFacts::Prepared(roots) = &self.named_place_roots else { return None; };
        let NamedPlaceRootIdentity::Lexical(binding) = roots.get(&base)? else { return None; };
        match inner.as_ref() {
            ScalarType::Array { length, .. } => Some(PreparedArrayExtent::Fixed(*length)),
            ScalarType::RuntimeArray { .. } => Some(PreparedArrayExtent::Runtime(binding)),
            _ => None,
        }
    }

    /// Metadata-only effect on a directly referenced local runtime array.
    /// Authenticates the typed occurrence and every operand; ownership and
    /// reference invalidation are still handled by the reference analyser.
    #[cfg(feature = "internal-checker")]
    pub(super) fn array_extent_rebind(&self,call:OccurrenceOrdinal)->Option<(&ReferenceBindingId,OccurrenceOrdinal)> {
        if !matches!(self.resolved_call_site(call)?.target,ResolvedCallTarget::Core(CoreOperationId::Rebind))
            || self.structure.checked_types.expressions.get(&call)!=Some(&ScalarType::Unit) {
            return None;
        }
        let edges=&self.structure.edges;
        let call_operand=|position|match edges.get(&(OccurrenceParent::Expression(call),OccurrenceEdge::CallArgument(position)))? {
            OccurrenceNode::Expression(expression)=>Some(*expression),
            _=>None,
        };
        let target=call_operand(0)?;
        let replacement=call_operand(1)?;
        let length=call_operand(2)?;
        let ScalarType::CheckedReference {inner,..}=self.structure.checked_types.expressions.get(&target)? else {return None;};
        let ScalarType::RuntimeArray {element,..}=inner.as_ref() else {return None;};
        let ScalarType::RawPointer(raw_element)=self.structure.checked_types.expressions.get(&replacement)? else {return None;};
        if raw_element.as_ref()!=element.as_ref() || self.structure.checked_types.expressions.get(&length)!=Some(&ScalarType::U64) {return None;}
        let expr_place=|expression| match edges.get(&(OccurrenceParent::Expression(expression),OccurrenceEdge::ExpressionPlace))? {
            OccurrenceNode::Place(place)=>Some(*place),
            _=>None,
        };
        let owner_place=expr_place(target)?;
        let replacement_place=expr_place(replacement)?;
        // These two addresses denote directly named slots, so evaluating
        // either has no hidden index, dereference, or computation effect.
        if [owner_place,replacement_place].iter().any(|&place|
            edges.contains_key(&(OccurrenceParent::Place(place),OccurrenceEdge::PlaceBase))) {return None;}
        let NamedPlaceRootFacts::Prepared(roots)=&self.named_place_roots else {return None;};
        let NamedPlaceRootIdentity::Lexical(owner)=roots.get(&owner_place)? else {return None;};
        let NamedPlaceRootIdentity::Lexical(backing)=roots.get(&replacement_place)? else {return None;};
        if backing==owner || self.structure.checked_types.places.get(&owner_place)!=Some(inner.as_ref())
            || self.structure.checked_types.places.get(&replacement_place)!=Some(element.as_ref())
            || !self.structure.checker_runtime_array_lengths.values().any(|(array,_)|array==owner) {return None;}
        Some((owner,length))
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn array_extent_rebind_region(&self,expression:OccurrenceOrdinal)->Option<(BlockOrdinal,OccurrenceOrdinal)> {
        let OccurrenceNode::Block(block)=*self.structure.edges.get(&(
            OccurrenceParent::Expression(expression),OccurrenceEdge::BlockBody))? else {return None;};
        let region=self.structure.blocks.get(block.0)?;
        let [item]=region.items.as_slice() else {return None;};
        let super::control::BlockItemKind::Evaluation {expression:call}=item.kind else {return None;};
        if !region.unsafe_context || self.structure.checked_types.expressions.get(&expression)!=Some(&ScalarType::Unit) {return None;}
        self.array_extent_rebind(call)?;
        Some((block,call))
    }

    #[cfg(feature = "internal-checker")]
    #[allow(dead_code)] // Consumed when the ordinary walker installs implicit helper activations.
    pub(super) fn checked_access_operands(&self, place: OccurrenceOrdinal) -> Option<CheckedAccessOperands> {
        let get = |edge| self.structure.edges.get(&(OccurrenceParent::Place(place), edge)).copied();
        let checked = &self.structure.checked_types;
        match *self.structure.checked_access.get(&place)? {
            CheckedAccessKind::FixedIndex { extent } => {
                let OccurrenceNode::Place(base) = get(OccurrenceEdge::PlaceBase)? else { return None; };
                let OccurrenceNode::Expression(index) = get(OccurrenceEdge::PlaceIndex)? else { return None; };
                let ScalarType::Array { length, .. } = checked.places.get(&base)? else { return None; };
                if *length != extent || checked.expressions.get(&index)? != &ScalarType::U64 {
                    return None;
                }
                Some(CheckedAccessOperands::FixedIndex { base, index, extent })
            }
            CheckedAccessKind::RuntimeIndex => {
                let OccurrenceNode::Place(base) = get(OccurrenceEdge::PlaceBase)? else { return None; };
                let OccurrenceNode::Expression(index) = get(OccurrenceEdge::PlaceIndex)? else { return None; };
                if !matches!(checked.places.get(&base)?, ScalarType::RuntimeArray { .. })
                    || checked.expressions.get(&index)? != &ScalarType::U64
                { return None; }
                Some(CheckedAccessOperands::RuntimeIndex { base, index })
            }
            CheckedAccessKind::NonNull => {
                let OccurrenceNode::Expression(pointer) = get(OccurrenceEdge::DereferencePointer)? else { return None; };
                if !matches!(checked.expressions.get(&pointer)?, ScalarType::CheckedReference { .. }) {
                    return None;
                }
                Some(CheckedAccessOperands::NonNull { pointer })
            }
        }
    }

    #[allow(dead_code)] // Structural handoff only; no guard control.
    pub(super) fn shared_checked_read_shape(&self, read: OccurrenceOrdinal) -> Option<SharedCheckedReadShape<'_>> {
        let edges = &self.structure.edges;
        let checked = &self.structure.checked_types;
        let OccurrenceNode::Place(place) = *edges.get(&(
            OccurrenceParent::Expression(read), OccurrenceEdge::ExpressionPlace,
        ))? else { return None; };
        let OccurrenceNode::Expression(pointer) = *edges.get(&(
            OccurrenceParent::Place(place), OccurrenceEdge::DereferencePointer,
        ))? else { return None; };
        let ScalarType::CheckedReference { mutability: super::ScalarReferenceMutability::Shared, inner }
            = checked.expressions.get(&pointer)? else { return None; };
        let result = checked.expressions.get(&read)?;
        // Address expressions have the same place edge but a pointer
        // result, while this corridor is an exact scalar value read.
        if !is_integer_type(result) || inner.as_ref() != result || checked.places.get(&place) != Some(result) {
            return None;
        }
        let PlainNameFacts::Prepared(names) = &self.plain_names else { return None; };
        let PlainNameIdentity::Lexical(binding) = names.get(&pointer)? else { return None; };
        // A direct declared parameter cannot be substituted with a lexical
        // name initialized by a call, alias or computed pointer expression.
        let [formal] = self.boundary.parameters.as_slice() else { return None; };
        let root = self.structure.blocks.get(self.structure.root.0)?;
        if binding.kind != ReferenceBindingKind::Declared || binding.declaration_span != formal.span
            || binding.block_span != root.span || checked.expressions.get(&pointer) != Some(&formal.ty)
        {
            return None;
        }
        Some(SharedCheckedReadShape { read, place, pointer, binding, result })
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn runtime_index_read_shape(
        &self, read: OccurrenceOrdinal,
    ) -> Option<(OccurrenceOrdinal, &ReferenceBindingId, &ReferenceBindingId)> {
        let OccurrenceNode::Place(place) = *self.structure.edges.get(&(
            OccurrenceParent::Expression(read), OccurrenceEdge::ExpressionPlace))?
        else { return None; };
        let CheckedAccessOperands::RuntimeIndex { base, index } = self.checked_access_operands(place)?
        else { return None; };
        let ScalarType::RuntimeArray { element, .. } = self.structure.checked_types.places.get(&base)?
        else { return None; };
        if self.structure.checked_types.expressions.get(&read)? != element.as_ref() { return None; }
        let NamedPlaceRootIdentity::Lexical(owner) = self.prepared_named_place_root(base)? else { return None; };
        let PlainNameIdentity::Lexical(index) = self.prepared_plain_name(index)? else { return None; };
        Some((place, owner, index))
    }

    /// Project only existing prepared identities. No checker-only rows, AST
    /// rewalk, control-flow fact, or runtime helper lowering is implied.
    pub(super) fn fixed_index_read_shape(&self, read: OccurrenceOrdinal) -> Option<FixedIndexReadShape<'_>> {
        let edges = &self.structure.edges;
        let checked = &self.structure.checked_types;
        let OccurrenceNode::Place(place) = *edges.get(&(
            OccurrenceParent::Expression(read), OccurrenceEdge::ExpressionPlace,
        ))? else { return None; };
        let OccurrenceNode::Place(base) = *edges.get(&(
            OccurrenceParent::Place(place), OccurrenceEdge::PlaceBase,
        ))? else { return None; };
        let OccurrenceNode::Expression(index) = *edges.get(&(
            OccurrenceParent::Place(place), OccurrenceEdge::PlaceIndex,
        ))? else { return None; };
        let ScalarType::Array { element, length, .. } = checked.places.get(&base)? else { return None; };
        let extent = usize::try_from(*length).ok()?;
        if extent == 0 { return None; }
        let result = checked.expressions.get(&read)?;
        if result != element.as_ref() || checked.expressions.get(&index) != Some(&ScalarType::U64) {
            return None;
        }
        let NamedPlaceRootFacts::Prepared(roots) = &self.named_place_roots else { return None; };
        let NamedPlaceRootIdentity::Lexical(base_binding) = roots.get(&base)? else { return None; };
        let PlainNameFacts::Prepared(names) = &self.plain_names else { return None; };
        let PlainNameIdentity::Lexical(index_binding) = names.get(&index)? else { return None; };
        Some(FixedIndexReadShape { read, place, base, index, base_binding, index_binding, result, extent })
    }

    #[cfg(feature = "internal-checker")]
    fn prepare_callback_relay(&self, source: &SourceIdentity, function_span: ByteSpan) -> Option<PreparedCallbackRelay> {
        let [callback, value] = self.boundary.parameters.as_slice() else { return None; };
        let ScalarType::Callable { parameters, outputs } = &callback.ty else { return None; };
        let [result]=outputs.outputs.as_slice() else {return None;};
        if !is_integer_type(&value.ty) || !matches!(parameters.as_slice(), [input] if input == &value.ty)
            || !matches!(result.ty,ScalarType::Unit|ScalarType::I32)
            || !matches!(self.boundary.results.as_slice(),[actual] if actual.ty==result.ty)
            || !self.checker_pure_calling_frame()
            || !self.structure.module_storage_uses.is_empty() || !self.callable_escapes.is_empty()
            || !self.conditionals.is_empty()
        { return None; }
        let [callback_id, value_id] = self.boundary.checker_parameter_bindings.as_deref()? else { return None; };
        let [call] = self.call_occurrences.as_slice() else { return None; };
        let root = self.structure.root;
        let block = self.structure.blocks.get(root.0)?;
        if block.unsafe_context { return None; }
        let (last, prefix) = block.items.split_last()?;
        let site=match last.kind {
            BlockItemKind::Evaluation {expression} if result.ty==ScalarType::Unit=>expression,
            BlockItemKind::FinalOutput(ref slot) if result.ty==ScalarType::I32 && slot.output==0=>slot.expression,
            _=>return None,
        };
        if site != call.ordinal { return None; }
        let origin = |binding: &ReferenceBindingId, aliases: &HashMap<ByteSpan, usize>| {
            if binding == callback_id { Some(0) }
            else if binding == value_id { Some(1) }
            else if &binding.source == source && binding.function_span == function_span
                && binding.block_span == block.span && binding.kind == super::ReferenceBindingKind::Declared
            { aliases.get(&binding.declaration_span).copied() }
            else { None }
        };
        let checked = &self.structure.checked_types.expressions;
        let mut aliases = HashMap::new();
        for item in prefix {
            let BlockItemKind::Binding(binding) = &item.kind else { return None; };
            let ([receiver], BindingInitialization::Outputs(outputs)) = (binding.receivers(), &binding.initialization)
                else { return None; };
            if receiver.position != 0 || receiver.contextual_storage.is_some() || !outputs.secondary.is_empty()
                || self.structure.edges.get(&(OccurrenceParent::Block(root), OccurrenceEdge::BindingRoot { item: item.position, output: 0 }))
                    != Some(&OccurrenceNode::Expression(outputs.primary))
            { return None; }
            let PlainNameIdentity::Lexical(binding) = self.prepared_plain_name(outputs.primary)? else { return None; };
            let axis = origin(binding,&aliases)?;
            let formal = &self.boundary.parameters.get(axis)?.ty;
            if !super::scalar_type_equal(formal,&receiver.ty)
                || !super::scalar_type_equal(checked.get(&outputs.primary)?,formal)
                || aliases.insert(receiver.span,axis).is_some()
            { return None; }
        }
        let argument = |position, axis, ty| {
            let OccurrenceNode::Expression(at) = self.structure.edges.get(&(
                OccurrenceParent::Expression(site),OccurrenceEdge::CallArgument(position),
            ))? else { return None; };
            let PlainNameIdentity::Lexical(binding) = self.prepared_plain_name(*at)? else { return None; };
            (origin(binding,&aliases) == Some(axis) && super::scalar_type_equal(checked.get(at)?,ty)).then_some(())
        };
        let signature = self.checked_call_signatures.get(&site)?;
        if signature.overload.is_some() || signature.overload_origin.is_some()
            || !matches!(signature.outputs.outputs.as_slice(), [output] if output.ty == result.ty)
        { return None; }
        match &self.sites.get(call.site)?.target {
            ResolvedCallTarget::LocalCallable(binding) if origin(binding,&aliases) == Some(0)
                && signature.parameters.as_slice() == parameters.as_slice() =>
            {
                argument(0,1,&value.ty)?;
                Some(PreparedCallbackRelay::Invoke(site))
            }
            ResolvedCallTarget::ModuleCallable { concrete: ConcreteCallSelection::Declaration, .. }
                if matches!(signature.parameters.as_slice(), [callable, operand]
                    if super::scalar_type_equal(callable,&callback.ty) && operand == &value.ty) =>
            {
                argument(0,0,&callback.ty)?;
                argument(1,1,&value.ty)?;
                Some(PreparedCallbackRelay::Forward(site))
            }
            _ => None,
        }
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn checker_closed_calling_frame(&self) -> bool {
        self.checker_closed_frame_allowing_snapshots() && self.structure.checker_selected_snapshots.is_empty()
    }

    #[cfg(feature = "internal-checker")]
    fn checker_closed_frame_allowing_snapshots(&self) -> bool {
        self.assignments.is_empty() && self.allocation_length_calls.is_empty()
            && self.arms.is_empty()
            && !self.structure.has_ordinary_contextual_places()
            && !self.structure.checker_has_bool_contextual_declaration
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn checker_fixed_index_analysis_frame(&self) -> bool {
        // Fixed-array proof uses prepared immutable snapshots as value
        // representations, not as assumptions or memory authority.
        self.checker_closed_frame_allowing_snapshots() && self.structure.checker_directives.is_empty()
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn checker_pure_calling_frame(&self) -> bool {
        self.checker_closed_calling_frame() && self.structure.checker_directives.is_empty()
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn checker_has_authored_match_history(&self) -> bool {
        self.structure.checker_has_authored_match_history
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn checker_returns_unit(&self) -> bool {
        matches!(self.boundary.results.as_slice(), [result] if result.ty == ScalarType::Unit)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn checker_named_route_frame(&self) -> bool {
        if self.checker_returns_unit() {
            // An ordinary closed Unit frame may check obligations, but a
            // predicate's hypothetical call isn't a real delegated call.
            self.checker_closed_calling_frame() && self.structure.checker_ordinary_directive_calls.is_empty()
        } else {
            self.checker_pure_calling_frame()
        }
    }

    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) fn contextual_formal(&self) -> Option<(&ReferenceBindingId, &ScalarType)> {
        self.contextual_formal.as_ref().map(|(binding, ty, _)| (binding, ty))
    }

    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) fn contextual_argument(&self, ordinal: OccurrenceOrdinal) -> Option<(&ReferenceBindingId, &ScalarType)> {
        self.contextual_calls.as_ref()?.get(&ordinal).map(|site| (&site.binding, &site.ty))
    }

    pub(super) fn resolved_call_site(&self, ordinal: OccurrenceOrdinal) -> Option<&ResolvedCallSite> {
        self.call_occurrences
            .binary_search_by_key(&ordinal.0, |association| association.ordinal.0)
            .ok()
            .and_then(|index| self.sites.get(self.call_occurrences[index].site))
    }

    pub(super) fn overload_reservations(&self) -> impl Iterator<Item = &ResolvedCallTarget> {
        self.overload_reservation_sites
            .iter()
            .map(|call| &self.sites[call.site].target)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn discarded_float_formal_read(&self, arg: OccurrenceOrdinal) -> bool {
        let Some(ty @ (ScalarType::F32 | ScalarType::F64)) = self.structure.checked_types.expressions.get(&arg) else { return false; };
        let Some(PlainNameIdentity::Lexical(id)) = self.prepared_plain_name(arg) else { return false; };
        self.boundary.checker_parameter_bindings.as_deref().is_some_and(|ids|
            ids.iter().zip(&self.boundary.parameters).any(|(formal, param)| formal == id && &param.ty == ty))
    }

    pub(super) fn prepared_plain_name(
        &self,
        ordinal: OccurrenceOrdinal,
    ) -> Option<&PlainNameIdentity> {
        match &self.plain_names {
            PlainNameFacts::Prepared(rows) => rows.get(&ordinal),
            PlainNameFacts::Raw => None,
        }
    }

    pub(super) fn prepared_lexical_member(
        &self,
        ordinal: OccurrenceOrdinal,
    ) -> Option<(&ReferenceBindingId, &ScalarStructFieldId)> {
        let MemberFacts::Prepared(rows) = &self.members else {
            return None;
        };
        match rows.get(&ordinal)? {
            PreparedMemberIdentity::Lexical { binding, field } => Some((binding, field)),
            PreparedMemberIdentity::ModuleDirect { .. } | PreparedMemberIdentity::Other => None,
        }
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn prepared_module_direct_member(
        &self,
        ordinal: OccurrenceOrdinal,
    ) -> Option<(&SourceSpan, &ScalarStructFieldId)> {
        let MemberFacts::Prepared(rows) = &self.members else { return None; };
        let PreparedMemberIdentity::ModuleDirect { declaration, field } = rows.get(&ordinal)? else { return None; };
        Some((declaration, field))
    }

    pub(super) fn prepared_direct_destination(
        &self,
        ordinal: OccurrenceOrdinal,
    ) -> Option<&DirectDestinationIdentity> {
        match &self.direct_destinations {
            DirectDestinationFacts::Prepared(rows) => rows.get(&ordinal),
            DirectDestinationFacts::Raw => None,
        }
    }

    pub(super) fn has_prepared_plain_name(&self, ordinal: OccurrenceOrdinal) -> bool {
        matches!(&self.plain_names, PlainNameFacts::Prepared(rows) if rows.contains_key(&ordinal))
    }

    pub(super) fn has_prepared_direct_destination(&self, ordinal: OccurrenceOrdinal) -> bool {
        matches!(&self.direct_destinations, DirectDestinationFacts::Prepared(rows) if rows.contains_key(&ordinal))
    }

    pub(super) fn has_prepared_named_place_root(&self, ordinal: OccurrenceOrdinal) -> bool {
        self.prepared_named_place_root(ordinal).is_some()
    }

    pub(super) fn prepared_named_place_root(
        &self,
        ordinal: OccurrenceOrdinal,
    ) -> Option<&NamedPlaceRootIdentity> {
        match &self.named_place_roots {
            NamedPlaceRootFacts::Prepared(rows) => rows.get(&ordinal),
            NamedPlaceRootFacts::Raw => None,
        }
    }
}

#[cfg(any(test, feature = "internal-checker"))]
pub(super) struct CheckerTargetQuery<'a> {
    pub(super) source: &'a SourceIdentity,
    pub(super) receiver: Option<&'a str>,
    pub(super) name: &'a str,
    #[cfg(feature = "internal-checker")]
    pub(super) watch_case_nesting: bool,
}

#[cfg(any(test, feature = "internal-checker"))]
#[derive(Debug, PartialEq, Eq)]
pub(super) struct ResolvedCheckerTarget {
    pub(super) target: ResolvedCallTarget,
    pub(super) declaration: (usize, usize),
}

pub(super) struct ProjectCallSiteResults {
    modules: Vec<Result<ModuleCallSites, ReferenceAnalysisError>>,
    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) checker_targets: Vec<Option<ResolvedCheckerTarget>>,
    #[cfg(feature = "internal-checker")]
    nested_proof_targets: HashMap<(usize, usize), NestedProofUses>,
    #[cfg(feature = "internal-checker")]
    nested_scalar_routes: NestedScalarRoutes,
    #[cfg(feature = "internal-checker")]
    pub(super) has_callable_value_uses: bool,
}

#[cfg(test)]
impl ProjectCallSiteResults {
    pub(super) fn module(&self, ordinal: usize) -> &ModuleCallSites {
        self.modules[ordinal].as_ref().unwrap()
    }
}

impl ProjectCallSiteResults {
    #[cfg(feature = "internal-checker")]
    pub(super) fn owned_direct_startup_callable_uses<'a>(&'a self, caller: &SourceIdentity, provider: Option<&SourceIdentity>, declarations: impl IntoIterator<Item = (&'a SourceIdentity, ByteSpan)>, rank_self: Option<(&'a SourceIdentity, usize, ByteSpan)>) -> Option<HashMap<(&'a SourceIdentity, ByteSpan), Vec<OccurrenceOrdinal>>> {
        if self.modules.len() != if provider.is_some() { 2 } else { 1 }
            || provider.is_some_and(|source| source == caller || source.project != caller.project || source.package != caller.package)
        { return None; }
        let mut sources = [caller, caller];
        if let Some(provider) = provider { sources[1] = provider; }
        self.owned_direct_startup_callable_uses_in(caller, &sources[..1 + usize::from(provider.is_some())], declarations, rank_self)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn owned_direct_startup_callable_uses_in<'a>(
        &'a self, caller: &SourceIdentity, sources: &[&SourceIdentity],
        declarations: impl IntoIterator<Item = (&'a SourceIdentity, ByteSpan)>, rank_self: Option<(&'a SourceIdentity, usize, ByteSpan)>,
    ) -> Option<HashMap<(&'a SourceIdentity, ByteSpan), Vec<OccurrenceOrdinal>>> {
        self.owned_startup_callable_uses_with_forwarder(caller, sources, declarations, rank_self, None)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn owned_startup_callable_uses_with_forwarder<'a>(
        &'a self, caller: &SourceIdentity, sources: &[&SourceIdentity],
        declarations: impl IntoIterator<Item = (&'a SourceIdentity, ByteSpan)>,
        rank_self: Option<(&'a SourceIdentity, usize, ByteSpan)>,
        forwarder: Option<(usize, OccurrenceOrdinal)>,
    ) -> Option<HashMap<(&'a SourceIdentity, ByteSpan), Vec<OccurrenceOrdinal>>> {
        Some(self.owned_startup_callable_uses_by_source(caller, sources, declarations, rank_self, forwarder, &[], false, &[], &[])?
            .into_iter().map(|(target, sites)| (target, sites.into_iter().map(|(_, site)| site).collect())).collect())
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn owned_startup_callable_uses_by_source<'a>(
        &'a self, caller: &SourceIdentity, sources: &[&SourceIdentity],
        declarations: impl IntoIterator<Item = (&'a SourceIdentity, ByteSpan)>,
        rank_self: Option<(&'a SourceIdentity, usize, ByteSpan)>,
        forwarder: Option<(usize, OccurrenceOrdinal)>,
        dormant: &[&SourceIdentity], allow_initialized_callers: bool, qualified_imports: &[&SourceIdentity],
        symbolic_forwarders: &[(&SourceIdentity, usize, OccurrenceOrdinal)],
    ) -> Option<HashMap<(&'a SourceIdentity, ByteSpan), Vec<(&'a SourceIdentity, OccurrenceOrdinal)>>> {
        if forwarder.is_some() && (sources.len() != 2 || rank_self.is_none()) { return None; }
        if sources.is_empty() || self.modules.len() != sources.len().checked_add(dormant.len())?
            || sources.first().copied() != Some(caller)
            || (!dormant.is_empty() && (rank_self.is_some() || forwarder.is_some()))
            || dormant.iter().any(|source| sources.contains(source)
                || (source.package == caller.package && source.project != caller.project))
            || (dormant.is_empty() && sources.iter().any(|source|
                (source.project != caller.project || source.package != caller.package)
                    && !qualified_imports.contains(source)))
        { return None; }
        let source_set = sources.iter().copied().collect::<HashSet<_>>();
        if source_set.len() != sources.len() { return None; }
        let mut startup_uses = declarations.into_iter().map(|(owner, span)| ((owner, span), Vec::new()))
            .collect::<HashMap<_, _>>();
        if startup_uses.keys().any(|(owner, _)|
            (owner.project != caller.project || owner.package != caller.package)
                && !qualified_imports.contains(owner))
        {
            return None;
        }
        if rank_self.is_some_and(|(owner, _, span)| !source_set.contains(owner) || !startup_uses.contains_key(&(owner, span))) {
            return None;
        }
        let candidate = |span: &SourceSpan, uses: &HashMap<(&SourceIdentity, ByteSpan), Vec<(&SourceIdentity, OccurrenceOrdinal)>>|
            uses.contains_key(&(&span.source, span.range));
        let resolved = |call: &ResolvedCallTarget, uses: &HashMap<(&SourceIdentity, ByteSpan), Vec<(&SourceIdentity, OccurrenceOrdinal)>>|
            matches!(call, ResolvedCallTarget::ModuleCallable { source, declaration_span, .. }
                if uses.contains_key(&(source, *declaration_span)));
        let mut work = 0;
        use super::checker_flow::charge_call_work;
        let allowed_dormant=dormant.iter().copied().collect::<HashSet<_>>();
        if allowed_dormant.len()!=dormant.len() {return None;}
        let mut saw_dormant=HashSet::with_capacity(dormant.len());
        let mut dormant_has_authored_callable = false;
        let mut omitted_dormant_lexical_edge = false;
        for module in &self.modules {
            let module = module.as_ref().ok()?;
            let is_dormant = !source_set.contains(&module.initialization.source);
            if is_dormant {
                if !allowed_dormant.contains(&module.initialization.source) || !saw_dormant.insert(&module.initialization.source) {
                    return None;
                }
            }
            let ModuleInitializationDetail::Occurrences(startup) = &module.initialization.detail else { return None; };
            charge_call_work(&mut work, startup.call_targets.len().saturating_add(startup.callable_escapes.len()))?;
            if startup.callable_escapes.iter().any(|span| candidate(span, &startup_uses)) { return None; }
            for (&site, call) in &startup.call_targets {
                match call {
                    ModuleInitializationCallTarget::Direct { declaration, concrete } if candidate(declaration, &startup_uses) => {
                        // This typed local site belongs to the separately
                        // inspected owner, so its initializer cannot run
                        // in this plan. It does not enroll or authenticate
                        // an actual invocation.
                        if is_dormant && declaration.source == module.initialization.source
                            && *concrete == ConcreteCallSelection::Declaration
                        { continue; }
                        let origin = &module.initialization.source;
                        let canonical_caller = origin == caller || (allow_initialized_callers && origin != &declaration.source
                            && source_set.contains(origin) && origin.project == caller.project && origin.package == caller.package);
                        if !canonical_caller || *concrete != ConcreteCallSelection::Declaration { return None; }
                        startup_uses.get_mut(&(&declaration.source, declaration.range))?.push((origin, site));
                    }
                    ModuleInitializationCallTarget::Generic { declaration, .. }
                        | ModuleInitializationCallTarget::CallableBinding(declaration) if candidate(declaration, &startup_uses) => return None,
                    _ => {},
                }
            }
            charge_call_work(&mut work, module.functions.len())?;
            for (&item, function) in &module.functions {
                charge_call_work(&mut work, function.arms.len())?;
                for body in std::iter::once(function).chain(&function.arms) {
                    charge_call_work(&mut work, body.sites.len().saturating_add(body.allocation_length_call_targets.len())
                        .saturating_add(body.callable_escapes.len()))?;
                    dormant_has_authored_callable |= is_dormant && !body.structure.checker_directives.is_empty();
                    if body.callable_escapes.iter().any(|span| candidate(span, &startup_uses))
                        || body.sites.iter().any(|site| {
                            if !resolved(&site.target, &startup_uses) { return false; }
                            // This separately inspected source has no namespace edge to
                            // or from startup. Its sole selected proof body is a closed
                            // leaf. A local concrete call is not an actual invocation
                            // unless a separate authored callable could seed symbolic
                            // analysis elsewhere in this module (checked after the census).
                            if is_dormant && std::ptr::eq(body, function)
                                && matches!(&site.target, ResolvedCallTarget::ModuleCallable {
                                    source, concrete: ConcreteCallSelection::Declaration, ..
                                } if source == &module.initialization.source)
                            {
                                omitted_dormant_lexical_edge = true;
                                return false;
                            }
                            // These exact ordinary edges are pre-validated from the
                            // typed calling frame. Their callers and providers are
                            // separately checked to have no startup activation.
                            if std::ptr::eq(body, function) && symbolic_forwarders.iter().any(|(owner, caller, call)|
                                *owner == &module.initialization.source && *caller == item
                                    && body.resolved_call_site(*call).is_some_and(|expected| std::ptr::eq(expected, site)))
                            {
                                return false;
                            }
                            let (ResolvedCallTarget::ModuleCallable {
                                source, declaration_span, concrete: ConcreteCallSelection::Declaration,
                            }, Some((self_owner, self_item, self_span))) = (&site.target, rank_self)
                                else { return true; };
                            if source != self_owner || *declaration_span != self_span || !std::ptr::eq(body, function) {
                                return true;
                            }
                            let recursive = &module.initialization.source == self_owner && item == self_item;
                            let forwarded = &module.initialization.source == caller
                                && forwarder.is_some_and(|(wrapper, occurrence)| item == wrapper
                                    && body.resolved_call_site(occurrence).is_some_and(|expected| std::ptr::eq(expected, site)));
                            !(recursive || forwarded)
                        })
                        || body.allocation_length_call_targets.values().any(|call| resolved(call, &startup_uses))
                    { return None; }
                }
            }
        }
        if saw_dormant != allowed_dormant
            || (omitted_dormant_lexical_edge && dormant_has_authored_callable)
        { return None; }
        Some(startup_uses)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn has_nested_proof_use(&self, target: (usize, usize)) -> bool {
        self.nested_proof_targets.contains_key(&target)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn exact_nested_scalar_proof_sites(&self, target: (usize, usize)) -> Option<&HashSet<SourceSpan>> {
        Some(&self.nested_proof_targets.get(&target)?.exact_scalar_sites)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn nested_proof_coverage(&self, target: (usize, usize)) -> Option<(usize, bool)> {
        let uses = self.nested_proof_targets.get(&target)?;
        Some((uses.exact_scalar_sites.len(), uses.unsupported))
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn close_nested_scalar_routes(
        &self, mut pending: Vec<NestedScalarCallable>, work: &mut usize,
    ) -> Option<HashSet<NestedScalarCallable>> {
        let mut routed = HashSet::new();
        if !pending.is_empty() && self.nested_scalar_routes.exhausted { return None; }
        while let Some(target) = pending.pop() {
            let callers = self.nested_scalar_routes.callers.get(&target).map_or(&[][..], Vec::as_slice);
            super::checker_flow::charge_call_work(work, callers.len().saturating_add(1))?;
            pending.extend(callers.iter().copied().filter(|&caller| routed.insert(caller)));
        }
        Some(routed)
    }

    pub(super) fn lookup_errors(&self) -> impl Iterator<Item = &ReferenceAnalysisError> {
        self.modules
            .iter()
            .filter_map(|module| module.as_ref().err())
    }

    #[cfg(test)]
    pub(super) fn remove_body_allocation_length_target(
        &mut self,
        module: usize,
        item: usize,
        arm: usize,
    ) -> (ByteSpan, usize) {
        let calls = &mut self.modules[module]
            .as_mut()
            .unwrap()
            .functions
            .get_mut(&item)
            .unwrap()
            .arms[arm];
        let ordinal = calls.allocation_length_calls[0];
        calls
            .allocation_length_call_targets
            .remove(&ordinal)
            .unwrap();
        (calls.occurrences[ordinal.0].span, ordinal.0)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn append_sealed_core_leaf(&mut self, mut leaf: Self) -> Option<()> {
        if leaf.modules.len() != 1 || !leaf.checker_targets.is_empty() || leaf.has_callable_value_uses
            || !leaf.nested_proof_targets.is_empty()
        {
            return None;
        }
        let module = leaf.modules.pop()?.ok()?;
        // An independently typed, sealed leaf has no relocatable
        // inter-module target. Future source that exceeds this contract
        // must go through the common resolver, not patch ordinal IDs.
        if module.functions.values().any(|body| !body.arms.is_empty()
            || !body.structure.checker_direct_targets.is_empty()
            || body.call_occurrences.iter().any(|site| !matches!(
                body.resolved_call_site(site.ordinal).map(|call| &call.target),
                Some(ResolvedCallTarget::Core(_))))
        ) {
            return None;
        }
        self.modules.push(Ok(module));
        Some(())
    }

    #[cfg(test)]
    pub(super) fn function(&self, module: usize, item: usize) -> &FunctionCallSites {
        self.function_body(module, item, None).unwrap()
    }

    pub(super) fn function_body(
        &self,
        module_ordinal: usize,
        item_ordinal: usize,
        arm_index: Option<usize>,
    ) -> Option<&FunctionCallSites> {
        let module = self.modules.get(module_ordinal)?.as_ref().ok()?;
        let function = module.functions.get(&item_ordinal)?;
        match arm_index {
            Some(arm) => function.arms.get(arm),
            None => Some(function),
        }
    }

    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) fn install_contextual_formal(
        &mut self, (module, item): (usize, usize), name: std::rc::Rc<str>, ty: ScalarType,
    ) -> Option<()> {
        if !is_integer_type(&ty) { return None; }
        let module = self.modules.get_mut(module)?.as_mut().ok()?;
        let body = module.functions.get_mut(&item)?;
        if body.contextual_formal.is_some() || !body.arms.is_empty() { return None; }
        let formal = super::contextual::contextual_formal(&module.initialization.source, body.contextual_owner.0);
        body.contextual_formal = Some((formal, ty, name));
        Some(())
    }

    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) fn install_contextual_call(
        &mut self, (caller_module, item): (usize, usize), (callee_module, callee): (usize, usize),
        supply: super::contextual::ContextualSupplyAuthority,
    ) -> Option<()> {
        let (occurrence, span, binding, name, ty) = supply.into_parts();
        let module = self.modules.get(callee_module)?.as_ref().ok()?;
        let receiver = module.functions.get(&callee)?;
        let (_, expected_type, expected_name) = receiver.contextual_formal.as_ref()?;
        if &ty != expected_type || &name != expected_name { return None; }
        let target = ResolvedCallTarget::ModuleCallable {
            source: module.initialization.source.clone(),
            declaration_span: receiver.contextual_owner.1,
            concrete: ConcreteCallSelection::Declaration,
        };
        let module = self.modules.get_mut(caller_module)?.as_mut().ok()?;
        let body = module.functions.get_mut(&item)?;
        if body.resolved_call_site(occurrence)?.target != target
            || !body.checked_call_signatures.contains_key(&occurrence)
            || body.occurrences.get(occurrence.0)?.span != span
            || binding.source != module.initialization.source || binding.function_span != body.contextual_owner.0
        {
            return None;
        }
        if matches!(binding.kind, ReferenceBindingKind::ContextualFormal)
            && body.contextual_formal.as_ref().is_none_or(|(formal, formal_type, formal_name)| {
                formal != &binding || formal_type != &ty || formal_name != &name
            })
        {
            return None;
        }
        match body.contextual_calls.get_or_insert_with(Default::default).entry(occurrence) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert(ContextualCallPlace { target, binding, ty });
                Some(())
            }
            std::collections::hash_map::Entry::Occupied(_) => None,
        }
    }

    pub(super) fn initialization_region(
        &self,
        module_ordinal: usize,
    ) -> Option<&ModuleInitializationRegion> {
        let calls = self.modules.get(module_ordinal)?.as_ref().ok()?;
        Some(&calls.initialization)
    }
}

#[cfg(test)]
pub(super) fn resolve_project_call_sites(modules: &[ScalarModule]) -> ProjectCallSiteResults {
    resolve_project_call_sites_impl(modules, OccurrenceTypingInputs::StructuralOnly, &[])
}

pub(super) fn resolve_project_call_sites_with_occurrences(
    modules: &[ScalarModule],
    occurrence_typing: Vec<PreparationOccurrenceTyping>,
) -> ProjectCallSiteResults {
    assert_eq!(modules.len(), occurrence_typing.len());
    resolve_project_call_sites_impl(
        modules,
        OccurrenceTypingInputs::Typed(occurrence_typing.into_iter()),
        #[cfg(any(test, feature = "internal-checker"))]
        &[],
    )
}

#[cfg(any(test, feature = "internal-checker"))]
pub(super) fn resolve_project_call_sites_with_checker_targets(
    modules: &[ScalarModule],
    occurrence_typing: Vec<PreparationOccurrenceTyping>,
    checker_targets: &[CheckerTargetQuery<'_>],
) -> ProjectCallSiteResults {
    if checker_targets.is_empty() {
        return resolve_project_call_sites_with_occurrences(modules, occurrence_typing);
    }
    assert_eq!(modules.len(), occurrence_typing.len());
    resolve_project_call_sites_impl(
        modules,
        OccurrenceTypingInputs::Typed(occurrence_typing.into_iter()),
        checker_targets,
    )
}

enum OccurrenceTypingInputs {
    Typed(std::vec::IntoIter<PreparationOccurrenceTyping>),
    #[cfg(test)]
    StructuralOnly,
}

fn resolve_project_call_sites_impl(
    modules: &[ScalarModule],
    mut occurrence_inputs: OccurrenceTypingInputs,
    #[cfg(any(test, feature = "internal-checker"))] checker_targets: &[CheckerTargetQuery<'_>],
) -> ProjectCallSiteResults {
    let views = modules
        .iter()
        .map(CallResolutionModule::module)
        .collect::<Vec<_>>();
    let declarations = CallDeclarationIndex::new(&views);
    #[cfg(feature = "internal-checker")]
    let mut declarations = declarations;
    #[cfg(any(test, feature = "internal-checker"))]
    let checker_targets = checker_targets.iter().map(|query| {
        let CallDeclaration::Function(source, declaration_span, CallFunctionKind::Ordinary, declaration) =
            declarations.callable(query.source, query.receiver, query.name)?
        else {
            return None;
        };
        #[cfg(feature = "internal-checker")]
        {
            declarations.checker_proof_targets.insert((source, declaration_span));
            let same_package = query.source.project == source.project && query.source.package == source.package;
            let qualified = query.receiver.is_some() && query.source != source;
            let case_candidate = query.watch_case_nesting && matches!(
                &modules[declaration.0].items[declaration.1],
                ScalarItem::Function(function) if matches!(&function.signature,
                    ScalarType::Callable { parameters, outputs } if matches!(
                        (parameters.as_slice(), outputs.outputs.as_slice()),
                        ([input], [output]) if is_integer_type(input) && input == &output.ty))
            );
            let literal_candidate = matches!(&modules[declaration.0].items[declaration.1],
                ScalarItem::Function(function) if matches!(&function.signature,
                    ScalarType::Callable { parameters, outputs } if matches!(parameters.as_slice(), [] | [_])
                        && matches!(outputs.outputs.as_slice(), [output] if matches!(output.ty, ScalarType::Bool | ScalarType::Char))));
            let exact_scalar = matches!(&modules[declaration.0].items[declaration.1],
                ScalarItem::Function(function) if matches!(&function.signature,
                    ScalarType::Callable { parameters, outputs } if matches!(outputs.outputs.as_slice(), [output]
                        if (output.ty == ScalarType::Bool && matches!(parameters.as_slice(), [] | [_]))
                            || (qualified && is_integer_type(&output.ty)
                                && matches!(parameters.as_slice(), [input] if is_integer_type(input))))));
            let result_pair_candidate = matches!(&modules[declaration.0].items[declaration.1],
                ScalarItem::Function(function) if matches!(&function.signature,
                    ScalarType::Callable { parameters, outputs } if matches!(parameters.as_slice(), [] | [_])
                        && parameters.iter().all(is_integer_type)
                        && matches!(outputs.outputs.as_slice(), [first, second]
                            if super::checker_flow::is_result_pair_atom(&first.ty)
                                && super::checker_flow::is_result_pair_atom(&second.ty))));
            let array_candidate = matches!(&modules[declaration.0].items[declaration.1],
                ScalarItem::Function(function) if matches!(&function.signature,
                    ScalarType::Callable { parameters, outputs } if matches!(parameters.as_slice(), [] | [_] | [_, _])
                        && parameters.iter().all(is_integer_type)
                        && matches!(outputs.outputs.as_slice(), [output]
                            if matches!(&output.ty, ScalarType::Array { element, .. } if is_integer_type(element)))));
            if same_package && (qualified || case_candidate || literal_candidate || result_pair_candidate || array_candidate) {
                let watch = declarations.nested_proof_watch.entry((source, declaration_span))
                    .or_insert_with(|| ProofTargetUse { declaration, exact_scalar, qualified_scalar: false, nested: std::cell::RefCell::default() });
                watch.exact_scalar |= exact_scalar;
                if exact_scalar {
                    declarations.nested_scalar_sources.insert(source);
                    if qualified && !literal_candidate {
                        watch.qualified_scalar = true;
                        declarations.nested_scalar_sources.insert(query.source);
                    }
                }
            }
        }
        Some(ResolvedCheckerTarget {
            target: ResolvedCallTarget::ModuleCallable {
                source: source.clone(),
                declaration_span,
                concrete: ConcreteCallSelection::Declaration,
            },
            declaration,
        })
    }).collect::<Vec<_>>();
    let modules = modules
        .iter()
        .map(|module| {
            let (select_executable_calls, occurrence_typing) = match &mut occurrence_inputs {
                OccurrenceTypingInputs::Typed(occurrences) => (
                    true,
                    occurrences.next().expect("one typing table per module"),
                ),
                #[cfg(test)]
                OccurrenceTypingInputs::StructuralOnly => {
                    (false, PreparationOccurrenceTyping::default())
                }
            };
            resolve_module_call_sites(
                &module.source,
                &module.items,
                &module.namespace_bindings,
                &declarations,
                module.resolved_assignment_outputs.as_map(),
                select_executable_calls,
                occurrence_typing,
            )
        })
        .collect();
    ProjectCallSiteResults {
        #[cfg(any(test, feature = "internal-checker"))]
        checker_targets,
        modules,
        #[cfg(feature = "internal-checker")]
        nested_proof_targets: declarations.nested_proof_watch.into_values()
            .filter_map(|target| {
                let uses = target.nested.into_inner();
                (uses.unsupported || !uses.exact_scalar_sites.is_empty()).then_some((target.declaration, uses))
            }).collect(),
        #[cfg(feature = "internal-checker")]
        nested_scalar_routes: declarations.nested_scalar_routes.into_inner(),
        #[cfg(feature = "internal-checker")]
        has_callable_value_uses: declarations.has_callable_value_uses.into_inner(),
    }
}

#[derive(Eq, PartialEq)]
struct CallSiteSpan(ByteSpan);

impl Ord for CallSiteSpan {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        #[cfg(test)]
        call_site_comparisons::record();
        (self.0.start, self.0.end).cmp(&(other.0.start, other.0.end))
    }
}

impl PartialOrd for CallSiteSpan {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Copy)]
struct CallableTargetResolver<'a> {
    source: &'a SourceIdentity,
    function_span: ByteSpan,
    declarations: &'a CallDeclarationIndex<'a>,
}

struct CallableWalk<'a> {
    target_resolver: CallableTargetResolver<'a>,
    #[cfg(feature = "internal-checker")]
    checker_name_span: ByteSpan,
    #[cfg(feature = "internal-checker")]
    checker_scalar_route: Option<NestedScalarCaller>,
    #[cfg(feature = "internal-checker")]
    checker_fixed_array_output: bool,
    prepared: bool,
    assignment_outputs: &'a HashMap<ResolvedAssignmentOutputId, ScalarType>,
    sites: Vec<ResolvedCallSite>,
    site_by_span: BTreeMap<CallSiteSpan, usize>,
    call_occurrences: Vec<CallOccurrence>,
    declared_unsafe_calls: BTreeSet<usize>,
    overload_reservation_sites: Vec<CallOccurrence>,
    query_allocation_outputs: HashMap<(BlockOrdinal, usize), BindingOutputs>,
}

enum WalkMode<'a> {
    Callable(CallableWalk<'a>),
    CallableAllocationLength(CallableTargetResolver<'a>),
    ModuleInitialization {
        source: &'a SourceIdentity,
        declarations: &'a CallDeclarationIndex<'a>,
    },
    StructuralOnly,
}

#[derive(Clone, Copy)]
struct WalkBinding {
    declaration_span: ByteSpan,
    block_span: ByteSpan,
    introduced_by_assignment: bool,
}

impl WalkBinding {
    fn initializer_id(self) -> InitializationLocal {
        InitializationLocal {
            declaration_span: self.declaration_span,
            block_span: self.block_span,
        }
    }

    fn reference_id(self, source: &SourceIdentity, function_span: ByteSpan) -> ReferenceBindingId {
        ReferenceBindingId {
            source: source.clone(),
            function_span,
            declaration_span: self.declaration_span,
            block_span: self.block_span,
            kind: ReferenceBindingKind::Declared,
        }
    }
}

fn initializer_storage(
    name: &str,
    names: &BTreeMap<String, WalkBinding>,
    source: &SourceIdentity,
    declarations: &CallDeclarationIndex<'_>,
) -> Option<InitializationStorage> {
    if let Some(binding) = names.get(name) {
        Some(InitializationStorage::Lexical(binding.initializer_id()))
    } else {
        declarations
            .value_token(source, name)
            .map(InitializationStorage::Module)
    }
}

#[derive(Default)]
struct WalkScope {
    names: BTreeMap<String, WalkBinding>,
    types: BTreeMap<String, ScalarType>,
}

struct StructuralWalker<'a, 'typing> {
    mode: WalkMode<'a>,
    occurrence_typing: &'typing mut PreparationOccurrenceTyping,
    checked_call_signatures: HashMap<OccurrenceOrdinal, CheckedCallSignature>,
    plain_names: PlainNameFacts,
    named_place_roots: NamedPlaceRootFacts,
    direct_destinations: DirectDestinationFacts,
    members: MemberFacts,
    allocation_length_call_targets: HashMap<OccurrenceOrdinal, ResolvedCallTarget>,
    initialization_call_targets: HashMap<OccurrenceOrdinal, ModuleInitializationCallTarget>,
    initialization_identities: InitializationIdentities,
    callable_escapes: HashSet<SourceSpan>,
    initialization_reservations: Vec<(usize, OccurrenceOrdinal, bool)>,
    initialization_item: usize,
    reserve_legacy_blocks: Vec<bool>,
    reserve_legacy_occurrences: Vec<bool>,
    structural_calls: Vec<OccurrenceOrdinal>,
    occurrences: Vec<OccurrenceMetadata>,
    structure: OccurrenceStructure,
    assignments: HashMap<(BlockOrdinal, usize), AssignmentGroup>,
    conditionals: HashMap<OccurrenceOrdinal, ConditionalRegion>,
    #[cfg(any(test, feature = "internal-checker"))]
    initializer_predicates: HashMap<OccurrenceOrdinal, super::checker_directive::InitializerPredicate>,
    short_circuits: HashMap<OccurrenceOrdinal, ShortCircuitRegion>,
}

impl<'a, 'typing> StructuralWalker<'a, 'typing> {
    fn new(
        mode: WalkMode<'a>,
        span: ByteSpan,
        occurrence_typing: &'typing mut PreparationOccurrenceTyping,
    ) -> Self {
        let (plain_names, named_place_roots, members) = match &mode {
            WalkMode::Callable(callable) if callable.prepared => (
                PlainNameFacts::Prepared(HashMap::new()),
                NamedPlaceRootFacts::Prepared(HashMap::new()),
                MemberFacts::Prepared(HashMap::new()),
            ),
            _ => (
                PlainNameFacts::Raw,
                NamedPlaceRootFacts::Raw,
                MemberFacts::Raw,
            ),
        };
        Self {
            direct_destinations: match &mode {
                WalkMode::Callable(callable) if callable.prepared => {
                    DirectDestinationFacts::Prepared(HashMap::new())
                }
                _ => DirectDestinationFacts::Raw,
            },
            mode,
            occurrence_typing,
            checked_call_signatures: HashMap::new(),
            plain_names,
            named_place_roots,
            members,
            allocation_length_call_targets: HashMap::new(),
            initialization_call_targets: HashMap::new(),
            initialization_identities: InitializationIdentities::default(),
            callable_escapes: HashSet::new(),
            initialization_reservations: Vec::new(),
            initialization_item: 0,
            reserve_legacy_blocks: vec![true],
            reserve_legacy_occurrences: Vec::new(),
            structural_calls: Vec::new(),
            occurrences: Vec::new(),
            structure: OccurrenceStructure::new(span),
            assignments: HashMap::new(),
            conditionals: HashMap::new(),
            #[cfg(any(test, feature = "internal-checker"))]
            initializer_predicates: HashMap::new(),
            short_circuits: HashMap::new(),
        }
    }

    fn storage_use(
        structure: &mut OccurrenceStructure,
        declarations: &CallDeclarationIndex<'_>,
        source: &SourceIdentity,
        name: &str,
        ordinal: OccurrenceOrdinal,
        role: ModuleStorageRole,
    ) {
        let Some((span, ScalarType::Struct(_))) = declarations.binding(source, name) else {
            return;
        };
        structure.module_storage_uses.entry(SourceSpan::new(source.clone(), span))
            .or_default().push((ordinal, role));
    }

    fn reserve_legacy(&self, parent: OccurrenceParent, edge: OccurrenceEdge) -> bool {
        let admitted = match parent {
            OccurrenceParent::Block(block) => self.reserve_legacy_blocks[block.0],
            OccurrenceParent::Expression(expression) | OccurrenceParent::Place(expression) => {
                self.reserve_legacy_occurrences[expression.0]
            }
        };
        admitted
            && !matches!(
                edge,
                OccurrenceEdge::BindingRoot { output: 1.., .. }
                    | OccurrenceEdge::BindingAllocationLength { .. }
                    | OccurrenceEdge::QueryAllocationPlaceholder { .. }
                    | OccurrenceEdge::AssignmentRhs { output: 1.., .. }
                    | OccurrenceEdge::AssignmentDestination { .. }
            )
    }

    fn record_occurrence(
        &mut self,
        role: OccurrenceRole,
        span: ByteSpan,
        parent: OccurrenceParent,
        edge: OccurrenceEdge,
    ) -> OccurrenceOrdinal {
        let ordinal = OccurrenceOrdinal(self.occurrences.len());
        self.reserve_legacy_occurrences
            .push(self.reserve_legacy(parent, edge));
        self.occurrences.push(OccurrenceMetadata {
            role,
            span,
            requires_plain_name: false,
            requires_direct_destination: false,
            #[cfg(feature = "internal-checker")]
            requires_initializer_qualified_destination: false,
            requires_named_place_root: false,
            initializer_member: InitializerMemberRequirement::NotRequired,
        });
        let node = match role {
            OccurrenceRole::Expression => OccurrenceNode::Expression(ordinal),
            OccurrenceRole::Place => OccurrenceNode::Place(ordinal),
        };
        assert!(self.structure.edges.insert((parent, edge), node).is_none());
        ordinal
    }

    fn expression(
        &mut self,
        expression: &ScalarExpression,
        names: &BTreeMap<String, WalkBinding>,
        types: &BTreeMap<String, ScalarType>,
        parent: OccurrenceParent,
        edge: OccurrenceEdge,
    ) -> Result<(), ReferenceAnalysisError> {
        self.expression_at(expression, names, types, parent, edge)
            .map(|_| ())
    }

    fn expression_at(
        &mut self,
        expression: &ScalarExpression,
        names: &BTreeMap<String, WalkBinding>,
        types: &BTreeMap<String, ScalarType>,
        parent: OccurrenceParent,
        edge: OccurrenceEdge,
    ) -> Result<OccurrenceOrdinal, ReferenceAnalysisError> {
        self.expression_at_with_initializer_statement(expression, names, types, parent, edge, false)
    }

    #[cfg(any(test, feature = "internal-checker"))]
    fn checker_predicate(
        &self,
        expression: &ScalarExpression,
        names: &BTreeMap<String, WalkBinding>,
    ) -> Option<super::checker_flow::CheckerPredicate> {
        use super::checker_flow::CheckerPredicate;
        if let ScalarExpression::Boolean { value, .. } = expression {
            return Some(CheckerPredicate::Boolean(*value));
        }
        self.checker_integer_predicate(expression, names).map(CheckerPredicate::Integer)
    }

    #[cfg(any(test, feature = "internal-checker"))]
    fn checker_branch_predicate(
        &self, expression: &ScalarExpression, names: &BTreeMap<String, WalkBinding>,
    ) -> Option<super::checker_flow::CheckerPredicate> {
        #[cfg(feature = "internal-checker")]
        use super::{checker_flow::CheckerPredicate, symbolic_integer::IntegerRelation};
        #[cfg(feature = "internal-checker")]
        if let ScalarExpression::Binary { operator, left, right, .. } = expression {
            if let (ScalarExpression::Name { name: lhs, .. }, ScalarExpression::Name { name: rhs, .. }) =
                (left.as_ref(), right.as_ref())
            {
                if lhs == rhs {
                    let relation = IntegerRelation::from_operator(operator)?;
                    let WalkMode::Callable(callable) = &self.mode else { return None; };
                    let PlainNameIdentity::Lexical(_) = callable.target_resolver.plain_name(lhs, names)? else {
                        return None;
                    };
                    let left_type = self.occurrence_typing.checked_expression_type(left)?;
                    let right_type = self.occurrence_typing.checked_expression_type(right)?;
                    if left_type == right_type && is_integer_type(left_type) {
                        return Some(CheckerPredicate::ProofReflexiveBranch(relation.accepts(std::cmp::Ordering::Equal)));
                    }
                    return None;
                }
            }
        }
        self.checker_predicate(expression, names)
    }

    #[cfg(any(test, feature = "internal-checker"))]
    fn checker_integer_predicate(
        &self,
        expression: &ScalarExpression,
        names: &BTreeMap<String, WalkBinding>,
    ) -> Option<super::checker_flow::IntegerPredicate> {
        use super::checker_flow::{concrete_integer_literal, IntegerComparison, IntegerPredicate};
        let WalkMode::Callable(callable) = &self.mode else {
            return None;
        };
        if let ScalarExpression::Binary { operator, left, right, .. } = expression {
            if let ScalarExpression::Contextual { binding, ty, .. } = left.as_ref() {
                super::symbolic_integer::IntegerRelation::from_operator(operator)?;
                if self.occurrence_typing.checked_expression_type(left)? != ty
                    || self.occurrence_typing.checked_expression_type(right)? != ty
                {
                    return None;
                }
                return Some(IntegerPredicate {
                    binding: binding.clone(), ty: ty.clone(), operator: operator.clone(),
                    bound: concrete_integer_literal(right)?.into_owned(),
                });
            }
        }
        let comparison = IntegerComparison::from_expression(expression)?;
        let PlainNameIdentity::Lexical(binding) =
            callable.target_resolver.plain_name(comparison.name, names)?
        else {
            return None;
        };
        let left_type = self.occurrence_typing.checked_expression_type(comparison.left)?;
        let right_type = self.occurrence_typing.checked_expression_type(comparison.right)?;
        comparison.typed(left_type, right_type, binding)
    }

    #[cfg(any(test, feature = "internal-checker"))]
    fn checked_callable_directive_predicate(
        &self, expression: &ScalarExpression, names: &BTreeMap<String, WalkBinding>,
    ) -> Option<super::checker_flow::CheckerPredicate> {
        use super::{checker_flow::CheckerPredicate, symbolic_integer::IntegerRelation};
        let ScalarExpression::Binary { operator: BinaryOperator::Or, left, right, .. } = expression else {
            return self.checker_predicate(expression, names);
        };
        #[cfg(feature = "internal-checker")]
        let operands = [expression_span(left), expression_span(right)];
        let left = self.checker_integer_predicate(left, names)?;
        let right = self.checker_integer_predicate(right, names)?;
        if left.binding != right.binding || left.ty != right.ty {
            return None;
        }
        let lhs = IntegerRelation::from_operator(&left.operator)?;
        let rhs = IntegerRelation::from_operator(&right.operator)?;
        Some(CheckerPredicate::DirectiveDisjunction {
            binding: left.binding, ty: left.ty, atoms: [(lhs, left.bound), (rhs, right.bound)],
            #[cfg(feature = "internal-checker")]
            operands,
        })
    }

    #[cfg(any(test, feature = "internal-checker"))]
    fn checked_initializer_comparison<'expr>(
        &self,
        expression: &'expr ScalarExpression,
    ) -> Option<(super::symbolic_integer::IntegerRelation, &'expr ScalarExpression, &'expr ScalarExpression)> {
        let ScalarExpression::Binary { operator, left, right, .. } = expression else {
            return None;
        };
        let relation = super::symbolic_integer::IntegerRelation::from_operator(operator)?;
        let left_type = self.occurrence_typing.checked_expression_type(left)?;
        let right_type = self.occurrence_typing.checked_expression_type(right)?;
        (left_type == right_type && is_integer_type(left_type)).then_some((relation, left, right))
    }

    #[cfg(feature = "internal-checker")]
    fn ordinary_integer_comparison(
        &self, expression: &ScalarExpression, names: &BTreeMap<String, WalkBinding>, condition: Option<OccurrenceOrdinal>,
        allow_contextual: bool,
    ) -> Option<CheckerOrdinaryIntegerComparison> {
        let WalkMode::Callable(callable) = &self.mode else { return None; };
        let (relation, operands, ty, contextual) = if let Some(condition) = condition {
            let PlainNameFacts::Prepared(identities) = &self.plain_names else { return None; };
            return self.prepared_lexical_comparison(expression, condition, identities);
        } else {
            // Canonical directive conditions are elided from the occurrence
            // tree; resolve their checked operands once in the current scope.
            let (relation, left, right) = self.checked_initializer_comparison(expression)?;
            let ty = self.occurrence_typing.checked_expression_type(left)?.clone();
            let operand = |expression: &ScalarExpression| match expression {
                ScalarExpression::Name { name, .. } => {
                    let PlainNameIdentity::Lexical(id) = callable.target_resolver.plain_name(name, names)? else { return None; };
                    Some((id, false))
                }
                ScalarExpression::Contextual { binding, .. } if allow_contextual => Some((binding.clone(), true)),
                _ => None,
            };
            let (lhs, left_context) = operand(left)?;
            let (rhs, right_context) = operand(right)?;
            if left_context && right_context { return None; }
            (relation, [lhs, rhs], ty, left_context || right_context)
        };
        Some(CheckerOrdinaryIntegerComparison { operands, ty, relation, contextual })

    }

    /// This projection is shared by branch conditions and by Boolean
    /// locals computed from the same two typed lexical operands.
    #[cfg(feature = "internal-checker")]
    fn prepared_lexical_comparison(
        &self, expression: &ScalarExpression, occurrence: OccurrenceOrdinal,
        identities: &HashMap<OccurrenceOrdinal, PlainNameIdentity>,
    ) -> Option<CheckerOrdinaryIntegerComparison> {
        let ScalarExpression::Binary { operator, .. } = expression else { return None; };
        let relation = super::symbolic_integer::IntegerRelation::from_operator(operator)?;
        let lexical = |edge| {
            let OccurrenceNode::Expression(operand) =
                self.structure.edges.get(&(OccurrenceParent::Expression(occurrence), edge))?
            else { return None; };
            let PlainNameIdentity::Lexical(id) = identities.get(operand)? else { return None; };
            Some((id, self.structure.checked_types.expressions.get(operand)?))
        };
        let (left, left_ty) = lexical(OccurrenceEdge::BinaryLeft)?;
        let (right, right_ty) = lexical(OccurrenceEdge::BinaryRight)?;
        if left_ty != right_ty || !is_integer_type(left_ty) { return None; }
        Some(CheckerOrdinaryIntegerComparison {
            operands: [left.clone(), right.clone()],
            ty: left_ty.clone(),
            relation,
            contextual: false,
        })
    }

    #[cfg(feature = "internal-checker")]
    fn ordinary_bool_binding(
        &self, expression: &ScalarExpression, names: &BTreeMap<String, WalkBinding>, occurrence: Option<OccurrenceOrdinal>,
    ) -> Option<ReferenceBindingId> {
        let ScalarExpression::Name { name, .. } = expression else { return None; };
        let WalkMode::Callable(callable) = &self.mode else { return None; };
        let binding = if let Some(occurrence) = occurrence {
            if self.structure.checked_types.expressions.get(&occurrence) != Some(&ScalarType::Bool) { return None; }
            let PlainNameFacts::Prepared(identities) = &self.plain_names else { return None; };
            identities.get(&occurrence)?.clone()
        } else {
            if self.occurrence_typing.checked_expression_type(expression) != Some(&ScalarType::Bool) { return None; }
            callable.target_resolver.plain_name(name, names)?
        };
        let PlainNameIdentity::Lexical(binding) = binding else { return None; };
        Some(binding)
    }

    #[cfg(feature = "internal-checker")]
    fn completed_return_comparison(
        &self, condition:&ScalarExpression, names:&BTreeMap<String,WalkBinding>,
        types:&BTreeMap<String,ScalarType>,
    )->Option<CheckerCompletedReturnComparison> {
        let WalkMode::Callable(callable)=&self.mode else {return None;};
        if self.occurrence_typing.checked_expression_type(condition)!=Some(&ScalarType::Bool) {return None;}
        let ScalarExpression::Binary {operator:BinaryOperator::Equal,left,right,..}=condition
            else {return None;};
        let (saved,call)=match (left.as_ref(),right.as_ref()) {
            (saved @ ScalarExpression::Name{..},call @ ScalarExpression::Call{..})
            | (call @ ScalarExpression::Call{..},saved @ ScalarExpression::Name{..})=>(saved,call),
            _=>return None,
        };
        let ScalarExpression::Name{name,..}=saved else {return None;};
        let PlainNameIdentity::Lexical(saved_slot)=callable.target_resolver.plain_name(name,names)?
            else {return None;};
        let signature=self.occurrence_typing.checked_call_signature(call)?;
        let [result]=signature.outputs.outputs.as_slice() else {return None;};
        if !is_integer_type(&result.ty)
            || self.occurrence_typing.checked_expression_type(saved)!=Some(&result.ty)
            || self.occurrence_typing.checked_expression_type(call)!=Some(&result.ty)
        {return None;}
        let ScalarExpression::Call{arguments,..}=call else {return None;};
        if arguments.len()!=signature.parameters.len() {return None;}
        let mut origin=None;
        let (resolved,_)=callable.target_resolver.resolve(call,names,types,Some(signature),Some(&mut origin)).ok()?;
        let ResolvedCallTarget::ModuleCallable{source,declaration_span,concrete:ConcreteCallSelection::Declaration}=resolved
            else {return None;};
        if &source!=callable.target_resolver.source {return None;}
        let operands=arguments.iter().zip(&signature.parameters).map(|(argument,ty)|{
            if !is_integer_type(ty) || self.occurrence_typing.checked_expression_type(argument)!=Some(ty) {
                return None;
            }
            if let ScalarExpression::Name {name,..}=argument {
                let PlainNameIdentity::Lexical(slot)=callable.target_resolver.plain_name(name,names)?
                    else {return None;};
                return Some(CheckerDirectiveCallOperand::Lexical(slot));
            }
            let literal=super::checker_flow::concrete_integer_literal(argument)?;
            super::typecheck::integer_literal_fits_type(&literal,ty)
                .then(||CheckerDirectiveCallOperand::Literal(literal.into_owned()))
        }).collect::<Option<Vec<_>>>()?.into_boxed_slice();
        Some(CheckerCompletedReturnComparison{
            saved:saved_slot,
            call:CheckerOrdinaryDirectiveCall{target:origin?,source,declaration:declaration_span,operands},
            signature:signature.clone(),
        })
    }

    #[cfg(feature = "internal-checker")]
    fn ordinary_directive_call(
        &self, condition: &ScalarExpression, names: &BTreeMap<String, WalkBinding>,
        types: &BTreeMap<String, ScalarType>, signature: &CheckedCallSignature,
    ) -> Option<CheckerOrdinaryDirectiveCall> {
        let WalkMode::Callable(callable) = &self.mode else { return None; };
        let ScalarExpression::Call { arguments, .. } = condition else { return None; };
        let [output] = signature.outputs.outputs.as_slice() else { return None; };
        if output.ty != ScalarType::Bool || signature.parameters.len() != arguments.len() || arguments.len() > 2 {
            return None;
        }
        let mut origin = None;
        let (target, _) = callable.target_resolver.resolve(condition, names, types, Some(signature), Some(&mut origin)).ok()?;
        let ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete: ConcreteCallSelection::Declaration } = target
            else { return None; };
        if &source != callable.target_resolver.source { return None; }
        let operands = arguments.iter().zip(&signature.parameters).map(|(argument, ty)| {
            if self.occurrence_typing.checked_expression_type(argument)? != ty || (!is_integer_type(ty) && *ty != ScalarType::Bool) {
                return None;
            }
            match argument {
                ScalarExpression::Name { name, .. } => {
                    let PlainNameIdentity::Lexical(binding) = callable.target_resolver.plain_name(name, names)? else { return None; };
                    Some(CheckerDirectiveCallOperand::Lexical(binding))
                }
                ScalarExpression::Boolean { value, .. } if *ty == ScalarType::Bool =>
                    Some(CheckerDirectiveCallOperand::Literal(BigInt::from(u8::from(*value)))),
                _ if is_integer_type(ty) => {
                    let literal = super::checker_flow::concrete_integer_literal(argument)?;
                    super::typecheck::integer_literal_fits_type(&literal, ty)
                        .then(|| CheckerDirectiveCallOperand::Literal(literal.into_owned()))
                }
                _ => None,
            }
        }).collect::<Option<Vec<_>>>()?.into_boxed_slice();
        Some(CheckerOrdinaryDirectiveCall { target: origin?, source, declaration: declaration_span, operands })
    }

    #[cfg(feature = "internal-checker")]
    fn ordinary_bool_call(&self, expression: &ScalarExpression, call: OccurrenceOrdinal) -> Option<OccurrenceOrdinal> {
        let ScalarExpression::Call { arguments, .. } = expression else { return None; };
        let signature = self.checked_call_signatures.get(&call)?;
        let [output] = signature.outputs.outputs.as_slice() else { return None; };
        (output.ty == ScalarType::Bool && self.structure.checker_direct_targets.contains_key(&call)
            && signature.parameters.len() == arguments.len() && arguments.len() <= 2
            && signature.parameters.iter().all(|ty| is_integer_type(ty) || *ty == ScalarType::Bool))
            .then_some(call)
    }

    #[cfg(feature = "internal-checker")]
    fn ordinary_contextual_bool(
        &self, expression: &ScalarExpression, occurrence: Option<OccurrenceOrdinal>,
    ) -> Option<ReferenceBindingId> {
        let ScalarExpression::Contextual { binding, ty: ScalarType::Bool, .. } = expression else { return None; };
        if !matches!(self.mode, WalkMode::Callable(_)) { return None; }
        let ty = match occurrence {
            Some(ordinal) => self.structure.checked_types.expressions.get(&ordinal)?,
            None => self.occurrence_typing.checked_expression_type(expression)?,
        };
        (*ty == ScalarType::Bool).then(|| binding.clone())
    }

    #[cfg(feature = "internal-checker")]
    fn ordinary_compound(
        &self, expression: &ScalarExpression, names: &BTreeMap<String, WalkBinding>, occurrence: Option<OccurrenceOrdinal>,
    ) -> Option<CheckerOrdinaryBoolean> {
        if let Some(binding) = self.ordinary_contextual_bool(expression, occurrence) {
            return Some(CheckerOrdinaryBoolean::ContextualBinding(binding));
        }
        if let Some(binding) = self.ordinary_bool_binding(expression, names, occurrence) {
            return Some(CheckerOrdinaryBoolean::Binding(binding));
        }
        if let Some(call) = occurrence.and_then(|call| self.ordinary_bool_call(expression, call)) {
            return Some(CheckerOrdinaryBoolean::Call(call));
        }
        if let Some((input, ty)) = occurrence.and_then(|site| self.prepared_float_threshold(expression, site)) {
            return Some(CheckerOrdinaryBoolean::PureFloatThreshold { input, ty });
        }
        if !matches!(self.mode, WalkMode::Callable(_)) || !matches!(expression,
            ScalarExpression::Binary { operator: BinaryOperator::And | BinaryOperator::Or, .. }
                | ScalarExpression::Unary { operator: super::UnaryOperator::LogicalNot, .. })
        {
            return None;
        }
        Some(self.prepare_ordinary_boolean(expression, names, occurrence)
            .unwrap_or(CheckerOrdinaryBoolean::Opaque))
    }

    // Only already-walked branch expressions can authorize a computed
    // scalar operand; checker directive arguments are a different pathway.
    #[cfg(feature = "internal-checker")]
    fn prepared_difference_comparison(
        &self, expression: &ScalarExpression, comparison: OccurrenceOrdinal,
    ) -> Option<CheckerPreparedDifferenceComparison> {
        let ScalarExpression::Binary { operator, left, right, .. } = expression else { return None; };
        let relation = super::symbolic_integer::IntegerRelation::from_operator(operator)?;
        let ScalarExpression::Name { .. } = left.as_ref() else { return None; };
        let ScalarExpression::Binary { operator: BinaryOperator::Subtract, left: sub_left, right: sub_right, .. } =
            right.as_ref() else { return None; };
        let child = |parent, edge| {
            let OccurrenceNode::Expression(ordinal) = self.structure.edges.get(&(OccurrenceParent::Expression(parent), edge))?
                else { return None; };
            Some(*ordinal)
        };
        let lhs = child(comparison, OccurrenceEdge::BinaryLeft)?;
        let rhs = child(comparison, OccurrenceEdge::BinaryRight)?;
        let types = &self.structure.checked_types.expressions;
        let ty = types.get(&lhs)?.clone();
        if !is_integer_type(&ty) || types.get(&rhs)? != &ty || types.get(&comparison)? != &ScalarType::Bool {
            return None;
        }
        let PlainNameFacts::Prepared(identities) = &self.plain_names else { return None; };
        let PlainNameIdentity::Lexical(binding) = identities.get(&lhs)? else { return None; };
        let operand = |node: &ScalarExpression, edge| {
            let ordinal = child(rhs, edge)?;
            if types.get(&ordinal)? != &ty || self.structure.checker_contextual_occurrences.contains(&ordinal) {
                return None;
            }
            if let Some(value) = super::checker_flow::concrete_integer_literal(node)
                .filter(|value| super::typecheck::integer_literal_fits_type(value, &ty))
            {
                return Some(CheckerPreparedIntegerOperand::Literal(value.into_owned()));
            }
            if !matches!(node, ScalarExpression::Name { .. }) { return None; }
            let PlainNameIdentity::Lexical(source) = identities.get(&ordinal)? else { return None; };
            Some(CheckerPreparedIntegerOperand::Binding(source.clone()))
        };
        let operands = [operand(sub_left, OccurrenceEdge::BinaryLeft)?, operand(sub_right, OccurrenceEdge::BinaryRight)?];
        Some(CheckerPreparedDifferenceComparison { lhs: binding.clone(), rhs: operands, ty, relation })
    }

    #[cfg(feature = "internal-checker")]
    fn prepare_ordinary_boolean(
        &self, expression: &ScalarExpression, names: &BTreeMap<String, WalkBinding>,
        occurrence: Option<OccurrenceOrdinal>,
    ) -> Option<CheckerOrdinaryBoolean> {
        use CheckerOrdinaryBoolean as Boolean;
        enum Work<'a> {
            Visit(&'a ScalarExpression, Option<OccurrenceOrdinal>),
            Binary(bool),
            Not,
        }
        let child = |parent, edge| -> Option<Option<OccurrenceOrdinal>> {
            let Some(parent) = parent else { return Some(None); };
            let OccurrenceNode::Expression(child) = self.structure.edges.get(&(OccurrenceParent::Expression(parent), edge))?
                else { return None; };
            Some(Some(*child))
        };
        let mut pending = vec![Work::Visit(expression, occurrence)];
        let mut values = Vec::new();
        while let Some(work) = pending.pop() {
            let value = match work {
                Work::Visit(expression, occurrence) => match expression {
                    ScalarExpression::Boolean { value, .. } => Boolean::Constant(*value),
                    ScalarExpression::Binary {
                        operator: operator @ (BinaryOperator::And | BinaryOperator::Or), left, right, ..
                    } => {
                        pending.extend([
                            Work::Binary(*operator == BinaryOperator::And),
                            Work::Visit(right, child(occurrence, OccurrenceEdge::BinaryRight)?),
                            Work::Visit(left, child(occurrence, OccurrenceEdge::BinaryLeft)?),
                        ]);
                        continue;
                    }
                    ScalarExpression::Unary { operator: super::UnaryOperator::LogicalNot, operand, .. } => {
                        pending.extend([Work::Not, Work::Visit(operand, child(occurrence, OccurrenceEdge::UnaryOperand)?)]);
                        continue;
                    }
                    _ => {
                        if let Some(binding) = self.ordinary_contextual_bool(expression, occurrence) {
                            Boolean::ContextualBinding(binding)
                        } else if let Some(binding) = self.ordinary_bool_binding(expression, names, occurrence) {
                            Boolean::Binding(binding)
                        } else if let Some(call) = occurrence.and_then(|call| self.ordinary_bool_call(expression, call)) {
                            Boolean::Call(call)
                        } else if let Some(comparison) = self.ordinary_integer_comparison(expression, names, occurrence, false) {
                            Boolean::Lexical(comparison)
                        } else if let Some(predicate) = self.ordinary_literal_predicate(expression, names, occurrence) {
                            Boolean::Integer(predicate)
                        } else if let Some(comparison) = occurrence.and_then(|site| self.prepared_difference_comparison(expression, site)) {
                            Boolean::Difference(Box::new(comparison))
                        } else {
                            Boolean::Opaque
                        }
                    }
                },
                Work::Binary(and) => {
                    let right = values.pop()?;
                    let left = values.pop()?;
                    let operands = Box::new([left, right]);
                    if and { Boolean::And(operands) } else { Boolean::Or(operands) }
                }
                Work::Not => Boolean::Not(Box::new(values.pop()?)),
            };
            values.push(value);
        }
        (values.len() == 1).then(|| values.pop()).flatten()
    }

    #[cfg(feature = "internal-checker")]
    fn prepared_float_threshold(&self, expression: &ScalarExpression, site: OccurrenceOrdinal) -> Option<(ReferenceBindingId, ScalarType)> {
        let ScalarExpression::Binary { operator, left, right, .. } = expression else { return None; };
        if !matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual | BinaryOperator::Less
            | BinaryOperator::LessEqual | BinaryOperator::Greater | BinaryOperator::GreaterEqual)
        { return None; }
        let types = &self.structure.checked_types.expressions;
        if types.get(&site)? != &ScalarType::Bool { return None; }
        let child = |edge| {
            let OccurrenceNode::Expression(child) = self.structure.edges.get(&(OccurrenceParent::Expression(site), edge))?
                else { return None; };
            Some(*child)
        };
        let [a, b] = [child(OccurrenceEdge::BinaryLeft)?, child(OccurrenceEdge::BinaryRight)?];
        let ty = types.get(&a)?;
        if !matches!(ty, ScalarType::F32 | ScalarType::F64) || types.get(&b)? != ty { return None; }
        let PlainNameFacts::Prepared(identities) = &self.plain_names else { return None; };
        for (name, ordinal, constant) in [(left.as_ref(), a, right.as_ref()), (right.as_ref(), b, left.as_ref())] {
            let literal = matches!(constant, ScalarExpression::Float { .. })
                || matches!(constant, ScalarExpression::Unary { operator: super::UnaryOperator::Negate, operand, .. }
                    if matches!(operand.as_ref(), ScalarExpression::Float { .. }));
            if matches!(name, ScalarExpression::Name { .. }) && literal {
                let PlainNameIdentity::Lexical(input) = identities.get(&ordinal)? else { return None; };
                return Some((input.clone(), ty.clone()));
            }
        }
        None
    }

    #[cfg(feature = "internal-checker")]
    fn ordinary_literal_predicate(
        &self, expression: &ScalarExpression, names: &BTreeMap<String, WalkBinding>, occurrence: Option<OccurrenceOrdinal>,
    ) -> Option<super::checker_flow::IntegerPredicate> {
        let comparison = super::checker_flow::IntegerComparison::from_expression(expression)?;
        let Some(occurrence) = occurrence else { return self.checker_integer_predicate(expression, names); };
        let child = |edge| {
            let OccurrenceNode::Expression(child) = self.structure.edges.get(&(OccurrenceParent::Expression(occurrence), edge))?
                else { return None; };
            Some(*child)
        };
        let left = child(OccurrenceEdge::BinaryLeft)?;
        let right = child(OccurrenceEdge::BinaryRight)?;
        let PlainNameFacts::Prepared(identities) = &self.plain_names else { return None; };
        let PlainNameIdentity::Lexical(binding) = identities.get(&left)? else { return None; };
        let types = &self.structure.checked_types.expressions;
        comparison.typed(types.get(&left)?, types.get(&right)?, binding.clone())
    }

    #[cfg(any(test, feature = "internal-checker"))]
    fn checked_bool_initializer_predicate(
        &self,
        expression: &ScalarExpression,
        names: &BTreeMap<String, WalkBinding>,
        hypothetical_types: Option<&BTreeMap<String, ScalarType>>,
    ) -> Option<super::checker_directive::InitializerPredicate> {
        #[cfg(feature = "internal-checker")]
        if matches!(expression,
            ScalarExpression::Binary { operator: BinaryOperator::And | BinaryOperator::Or, .. }
                | ScalarExpression::Unary { operator: super::UnaryOperator::LogicalNot, .. }
                | ScalarExpression::Call { .. })
            || self.checked_initializer_boolean_comparison(expression).is_some()
        {
            return Some(self.prepare_initializer_logic(expression, names, hypothetical_types));
        }
        self.checked_initializer_predicate_atom(expression, names)
    }

    #[cfg(feature = "internal-checker")]
    fn checked_initializer_boolean_comparison(&self, expression: &ScalarExpression) -> Option<bool> {
        let ScalarExpression::Binary { operator, left, right, .. } = expression else { return None; };
        matches!(operator,BinaryOperator::Equal | BinaryOperator::NotEqual)
            .then_some(())?;
        [left,right].into_iter().all(|operand|
            self.occurrence_typing.checked_expression_type(operand)==Some(&ScalarType::Bool))
            .then_some(*operator==BinaryOperator::Equal)
    }

    #[cfg(feature = "internal-checker")]
    fn prepare_initializer_logic(
        &self,
        expression: &ScalarExpression,
        names: &BTreeMap<String, WalkBinding>,
        hypothetical_types: Option<&BTreeMap<String, ScalarType>>,
    ) -> super::checker_directive::InitializerPredicate {
        use super::checker_directive::{InitializerLogic as Logic, InitializerPredicate};
        // Use a flat source-indexed arena: preparation, evaluation, and drop do
        // not need a depth limit or a native stack frame per connective.
        let mut nodes = vec![Logic::Opaque];
        let mut pending = vec![(0, expression)];
        while let Some((index, expression)) = pending.pop() {
            let bool_comparison = self.checked_initializer_boolean_comparison(expression);
            if let (ScalarExpression::Binary { left, right, .. }, Some(for_equal)) = (expression, bool_comparison) {
                let left_index = nodes.len();
                let right_index = left_index + 1;
                nodes.extend([Logic::Opaque, Logic::Opaque]);
                pending.extend([(right_index,right.as_ref()),(left_index,left.as_ref())]);
                nodes[index] = Logic::Compare { left: left_index, right: right_index, for_equal };
                continue;
            }
            nodes[index] = match expression {
                ScalarExpression::Binary {
                    operator: operator @ (BinaryOperator::And | BinaryOperator::Or), left, right, ..
                } => {
                    let left_index = nodes.len();
                    let right_index = left_index + 1;
                    nodes.extend([Logic::Opaque, Logic::Opaque]);
                    pending.extend([(right_index, right.as_ref()), (left_index, left.as_ref())]);
                    if *operator == BinaryOperator::And {
                        Logic::And(left_index, right_index)
                    } else {
                        Logic::Or(left_index, right_index)
                    }
                }
                ScalarExpression::Unary { operator: super::UnaryOperator::LogicalNot, operand, .. } => {
                    let child = nodes.len();
                    nodes.push(Logic::Opaque);
                    pending.push((child, operand.as_ref()));
                    Logic::Not(child)
                }
                ScalarExpression::Call { arguments, .. } if hypothetical_types.is_some() => {
                    let mut prepare = || {
                        use super::checker_directive::{HypotheticalArgument as Argument,
                            HypotheticalTarget as Target, InitializerFloatOperand as Float};
                        let WalkMode::ModuleInitialization { source, declarations } = &self.mode else { return None; };
                        let signature = self.occurrence_typing.checked_call_signature(expression)?;
                        if !matches!(signature.outputs.outputs.as_slice(), [result] if result.ty == ScalarType::Bool)
                            || signature.parameters.len() != arguments.len()
                        { return None; }
                        let mut direct = None;
                        let target = match initialization_call_target(source, declarations, expression, names, hypothetical_types?,
                                Some(signature), Some(&mut direct)).ok()? {
                            ModuleInitializationCallTarget::Direct { declaration, concrete: ConcreteCallSelection::Declaration } =>
                                Target::Direct {declaration,target:direct?},
                            ModuleInitializationCallTarget::CallableBinding(cell)
                                if signature.overload.is_none() && signature.overload_origin.is_none() => Target::Cell(cell),
                            _ => return None,
                        };
                        let mut boolean_nodes = Vec::new();
                        let args = arguments.iter().zip(&signature.parameters).map(|(arg, ty)| {
                            if self.occurrence_typing.checked_expression_type(arg)? != ty { return None; }
                            let cell = || {
                                let ScalarExpression::Name { name, .. } = arg else { return None; };
                                let InitializationStorage::Module(span) = initializer_storage(name, names, source, declarations)?
                                    else { return None; };
                                Some(span)
                            };
                            let value = match ty {
                                ScalarType::Bool => {
                                    let node=nodes.len()+boolean_nodes.len();
                                    boolean_nodes.push((node,arg));
                                    Argument::Boolean(node)
                                },
                                ScalarType::F32 | ScalarType::F64 => Argument::Float(
                                    super::checker_project::ranked_float::Atom::literal(arg,ty)
                                        .map(Float::Literal).or_else(|| cell().map(Float::Storage))?),
                                ty if is_integer_type(ty) => Argument::Integer(
                                    self.prepare_startup_integer_operand(arg,names,ty)?),
                                _ => return None,
                            };
                            Some((ty.clone(), value))
                        }).collect::<Option<Vec<_>>>()?;
                        nodes.resize(nodes.len()+boolean_nodes.len(),Logic::Opaque);
                        pending.extend(boolean_nodes);
                        Some(Logic::HypotheticalCall { target,arguments:args })
                    };
                    prepare().unwrap_or(Logic::Opaque)
                }
                ScalarExpression::Call { .. } => Logic::ActualCall,
                _ => self.checked_initializer_predicate_atom(expression, names)
                    .map_or(Logic::Opaque, Logic::Atom),
            };
        }
        InitializerPredicate::Logic(nodes)
    }

    #[cfg(feature = "internal-checker")]
    fn prepare_startup_integer_operand(
        &self, expression: &ScalarExpression, names: &BTreeMap<String, WalkBinding>, root_ty: &ScalarType,
    ) -> Option<Vec<super::checker_directive::StartupIntegerStep>> {
        use super::checker_directive::{StartupIntegerOperand as Operand,StartupIntegerStep as Step};
        let WalkMode::ModuleInitialization { source,declarations } = &self.mode else { return None; };
        let mut tape = Vec::new();
        let mut pending = vec![(expression,false)];
        while let Some((node,post)) = pending.pop() {
            let ty = if std::ptr::eq(node,expression) { root_ty } else { self.occurrence_typing.checked_expression_type(node)? };
            let expression=node;
            if !is_integer_type(ty) { return None; }
            match expression {
                ScalarExpression::Binary { operator,left,right,.. } if post =>
                    tape.push(Step::Operation(ty.clone(),operator.clone())),
                ScalarExpression::Binary { left,right,.. } =>
                    pending.extend([(expression,true),(right.as_ref(),false),(left.as_ref(),false)]),
                ScalarExpression::Unary { operator: super::UnaryOperator::Negate, operand, .. }
                    if !matches!(operand.as_ref(), ScalarExpression::Integer { .. }) =>
                {
                    if post {
                        tape.push(Step::Negate(ty.clone()));
                    } else {
                        pending.extend([(expression,true),(operand.as_ref(),false)]);
                    }
                }
                ScalarExpression::Unary { operator: super::UnaryOperator::BitwiseNot, operand, .. } => {
                    if post {
                        tape.push(Step::Complement(ty.clone()));
                    } else {
                        pending.extend([(expression,true),(operand.as_ref(),false)]);
                    }
                }
                ScalarExpression::Name { name,.. } => {
                    let storage = initializer_storage(name,names,source,declarations)?;
                    let operand = match storage {
                        InitializationStorage::Module(span) => Operand::Storage(span),
                        InitializationStorage::Lexical(local) => Operand::Lexical(local),
                    };
                    tape.push(Step::Operand(ty.clone(),operand));
                }
                ScalarExpression::Member { .. } => {
                    let slot=self.checked_qualified_initializer_slot(expression)?;
                    if &slot.ty!=ty {return None;}
                    tape.push(Step::Operand(ty.clone(),Operand::Qualified(slot)));
                }
                _ => tape.push(Step::Operand(ty.clone(),Operand::Literal(
                    super::checker_flow::concrete_integer_literal(expression)?.into_owned()))),
            }
        }
        Some(tape)
    }

    #[cfg(feature = "internal-checker")]
    fn checked_qualified_initializer_slot(&self,expression:&ScalarExpression)
        ->Option<super::checker_directive::QualifiedInitializerSlot>
    {
        let (ScalarExpression::Member {receiver,name,..},WalkMode::ModuleInitialization {source,declarations})=
            (expression,&self.mode) else {return None;};
        let CheckedMember::Module(owner)=self.occurrence_typing.checked_member(expression)? else {return None;};
        let qualifier=declarations.value_token(source,receiver)?;
        // This occurrence may already have published its checked result
        // while a parent guard prepared its predicate. The exact selected
        // module binding supplies the same type without consuming it twice.
        let (name_span,ty)=declarations.binding(owner,name)?;
        let declaration=SourceSpan::new(owner.clone(),name_span);
        Some(super::checker_directive::QualifiedInitializerSlot {qualifier,declaration,ty:ty.clone()})
    }

    #[cfg(any(test, feature = "internal-checker"))]
    fn checked_initializer_predicate_atom(
        &self,
        expression: &ScalarExpression,
        names: &BTreeMap<String, WalkBinding>,
    ) -> Option<super::checker_directive::InitializerPredicate> {
        use super::{checker_directive::{InitializerIntegerOperand, InitializerPredicate}, checker_flow::concrete_integer_literal};
        let WalkMode::ModuleInitialization { source, declarations } = &self.mode else {
            return None;
        };
        if let ScalarExpression::Boolean { value, .. } = expression {
            return Some(InitializerPredicate::Boolean(*value));
        }
        let storage = |expression: &ScalarExpression| {
            let ScalarExpression::Name { name, .. } = expression else { return None; };
            let InitializationStorage::Module(span) = initializer_storage(name, names, source, declarations)? else {
                return None;
            };
            Some(span)
        };
        if let Some(span) = storage(expression) {
            return Some(InitializerPredicate::BooleanStorage(span));
        }
        #[cfg(feature = "internal-checker")]
        if let ScalarExpression::Name { name, .. } = expression {
            if let Some(InitializationStorage::Lexical(local)) =
                initializer_storage(name, names, source, declarations)
            {
                return Some(InitializerPredicate::BooleanLexical(local));
            }
        }
        #[cfg(feature = "internal-checker")]
        if let Some(slot) = self.checked_qualified_initializer_slot(expression).filter(|slot|slot.ty==ScalarType::Bool) {
            return Some(InitializerPredicate::QualifiedBoolean(slot));
        }
        #[cfg(feature = "internal-checker")]
        if let ScalarExpression::Binary { operator, left, right, .. } = expression {
            let ty = self.occurrence_typing.checked_expression_type(left)?;
            if matches!(ty, ScalarType::F32 | ScalarType::F64) {
                use super::{
                    checker_directive::InitializerFloatOperand as Operand,
                    checker_project::ranked_float::Atom,
                    symbolic_integer::IntegerRelation,
                };
                if self.occurrence_typing.checked_expression_type(right)? != ty { return None; }
                let relation = IntegerRelation::from_operator(operator)?;
                let operand = |expression: &ScalarExpression| {
                    if let Some(value) = Atom::literal(expression, ty) {
                        Some(Operand::Literal(value))
                    } else {
                        match expression {
                            ScalarExpression::Name {name,..} => match initializer_storage(name,names,source,declarations)? {
                                InitializationStorage::Module(span) => Some(Operand::Storage(span)),
                                InitializationStorage::Lexical(local) => Some(Operand::Lexical(local)),
                            },
                            _ => self.checked_qualified_initializer_slot(expression).filter(|slot|&slot.ty==ty).map(Operand::Qualified),
                        }
                    }
                };
                let operands = Box::new([operand(left)?, operand(right)?]);
                return Some(InitializerPredicate::FloatComparison { relation, operands });
            }
        }
        let (relation, left, right) = self.checked_initializer_comparison(expression)?;
        let left_literal = concrete_integer_literal(left);
        let right_literal = concrete_integer_literal(right);
        if let (Some(left), Some(right)) = (&left_literal, &right_literal) {
            return Some(InitializerPredicate::Boolean(relation.accepts(left.as_ref().cmp(right.as_ref()))));
        }
        let operand = |expression: &ScalarExpression, literal: Option<std::borrow::Cow<'_, BigInt>>| {
            if let Some(value) = literal {
                return Some(InitializerIntegerOperand::Literal(value.into_owned()));
            }
            #[cfg(feature = "internal-checker")]
            if let Some(slot)=self.checked_qualified_initializer_slot(expression).filter(|slot|is_integer_type(&slot.ty)) {
                return Some(InitializerIntegerOperand::Qualified(slot));
            }
            #[cfg(feature = "internal-checker")]
            if let ScalarExpression::Name {name,..}=expression {
                if let Some(InitializationStorage::Lexical(local))=initializer_storage(name,names,source,declarations) {
                    return Some(InitializerIntegerOperand::Lexical(local));
                }
            }
            #[cfg(feature = "internal-checker")]
            if matches!(expression, ScalarExpression::Binary { .. }
                | ScalarExpression::Unary { operator: super::UnaryOperator::Negate | super::UnaryOperator::BitwiseNot, .. })
            {
                let ty = self.occurrence_typing.checked_expression_type(expression)?;
                return self.prepare_startup_integer_operand(expression, names, ty)
                    .map(InitializerIntegerOperand::Expression);
            }
            storage(expression).map(InitializerIntegerOperand::Storage)
        };
        let operands = Box::new([operand(left, left_literal)?, operand(right, right_literal)?]);
        Some(InitializerPredicate::IntegerComparison { relation, operands })
    }

    fn expression_at_with_initializer_statement(
        &mut self,
        expression: &ScalarExpression,
        names: &BTreeMap<String, WalkBinding>,
        types: &BTreeMap<String, ScalarType>,
        parent: OccurrenceParent,
        edge: OccurrenceEdge,
        initializer_statement: bool,
    ) -> Result<OccurrenceOrdinal, ReferenceAnalysisError> {
        let ordinal = self.record_occurrence(
            OccurrenceRole::Expression,
            expression_span(expression),
            parent,
            edge,
        );
        if matches!(
            expression,
            ScalarExpression::RawAddress { .. } | ScalarExpression::CheckedAddress { .. }
        ) {
            self.reserve_legacy_occurrences[ordinal.0] = false;
        }
        #[cfg(feature = "internal-checker")]
        if matches!(expression,ScalarExpression::RawAddress { .. }) {
            self.structure.checker_raw_addresses.insert(ordinal);
        }
        let mut typed_callable = false;
        if let Some(ty) = self.occurrence_typing.take_expression_type(expression) {
            typed_callable = matches!(&ty,
                ScalarType::Callable { outputs, .. } if matches!(outputs.outputs.as_slice(),
                    [ScalarOutput { ty: ScalarType::Struct(_), .. }]
                )
            );
            self.structure.checked_types.expressions.insert(ordinal, ty);
        }
        #[cfg(feature = "internal-checker")]
        let census_callable = matches!(self.structure.checked_types.expressions.get(&ordinal),
            Some(ScalarType::Callable { .. }));
        #[cfg(any(test, feature = "internal-checker"))]
        if let Some(marker) = self.occurrence_typing.take_checker_directive(expression) {
            use super::checker_directive::PreparedCheckerDirective;
            let ScalarExpression::Call { arguments, .. } = expression else {
                unreachable!("typed directive is a canonical call");
            };
            let condition = &arguments[0];
            let (predicate, initializer_predicate) = if matches!(self.mode, WalkMode::ModuleInitialization { .. }) {
                (None, self.checked_bool_initializer_predicate(condition, names, Some(types)))
            } else {
                (self.checked_callable_directive_predicate(condition, names), None)
            };
            #[cfg(feature = "internal-checker")]
            let (ordinary_predicate, exact_narrow_predicate) = {
                use super::{checker_directive::CheckerOperation, checker_flow::CheckerPredicate};
                let (ordinary, boolean_binding) = if predicate.is_none() {
                    if let Some(compound) = self.ordinary_compound(condition, names, None) {
                        let boolean_binding = matches!(compound, CheckerOrdinaryBoolean::Binding(_));
                        self.structure.checker_ordinary_booleans.insert(ordinal, compound);
                        (true, boolean_binding)
                    } else if let Some(comparison) = self.ordinary_integer_comparison(condition, names, None, marker.operation == CheckerOperation::Narrow) {
                        self.structure.checker_ordinary_integer_comparisons.insert(ordinal, comparison);
                        (true, false)
                    } else {
                        (false, false)
                    }
                } else {
                    (false, false)
                };
                let simple = matches!(predicate, Some(CheckerPredicate::Boolean(_) | CheckerPredicate::Integer(_)));
                self.structure.checker_has_simple_narrow |= marker.operation == CheckerOperation::Narrow && simple;
                self.structure.checker_has_nonsimple_directive |= !simple;
                self.structure.checker_has_nonexact_require |= marker.operation != CheckerOperation::Require || !simple;
                (simple || ordinary, simple || boolean_binding)
            };
            let call_signature = self.occurrence_typing.checked_call_signature(condition).cloned();
            #[cfg(feature = "internal-checker")]
            {
                let ordinary_call = call_signature.as_ref()
                    .and_then(|signature| self.ordinary_directive_call(condition, names, types, signature));
                let require = marker.operation == super::checker_directive::CheckerOperation::Require;
                // This is only a typed hypothetical receipt. Do not
                // add its call to the ordinary reachability/effect inventory.
                if require && predicate.is_none() {
                    if let Some(comparison)=self.completed_return_comparison(condition,names,types) {
                        self.structure.checker_completed_return_comparisons.insert(ordinal,comparison);
                    }
                }
                let ordinary = ordinary_predicate || ordinary_call.is_some();
                self.structure.checker_has_unsupported_ordinary_require |= !require || !ordinary;
                self.structure.checker_has_exact_boolean_narrow |= !require && exact_narrow_predicate;
                self.structure.checker_has_unsupported_boolean_narrow_body |=
                    if require { !ordinary } else { !exact_narrow_predicate };
                if let Some(receipt) = ordinary_call {
                    self.structure.checker_ordinary_directive_calls.insert(ordinal, receipt);
                }
            }
            #[allow(unused_mut)]
            let mut output = marker.output;
            #[cfg(feature = "internal-checker")]
            if let WalkMode::Callable(callable) = &self.mode {
                use super::checker_directive::{CheckerCode, CheckerStateSelection, CheckerStateType};
                if let CheckerCode::Lexical(name, ty, transform) = &output.code_value {
                    if let Some(PlainNameIdentity::Lexical(binding)) = callable.target_resolver.plain_name(name, names) {
                        output.code_value = CheckerCode::Binding(std::rc::Rc::new(binding), ty.clone(), *transform);
                    }
                }
                if let CheckerCode::Projection(selection, ty, _) = &mut output.code_value {
                    self.structure.resolve_snapshot_projection(selection, ty, names, types);
                }
                for file in output.state_files.iter_mut() {
                    if let CheckerStateType::Scalar(ty) = &file.ty {
                        self.structure.resolve_snapshot_projection(&mut file.selection, ty, names, types);
                    }
                    let CheckerStateSelection::Lexical(lexical) = &file.selection else { continue; };
                    if matches!(&file.ty, CheckerStateType::Nominal(_) | CheckerStateType::FixedArray) {
                        if let Some(key) = self.structure.snapshot_key(names, lexical) {
                            if let Some((shape, ())) = self.structure.select_snapshot(key, |_| Some(())) {
                                file.selection = CheckerStateSelection::Aggregate(shape);
                            }
                        }
                    } else if let Some(PlainNameIdentity::Lexical(binding)) = callable.target_resolver.plain_name(lexical, names) {
                        file.selection = CheckerStateSelection::Binding(binding);
                    }
                }
            }
            #[cfg(feature = "internal-checker")]
            if let WalkMode::ModuleInitialization { source, declarations } = &self.mode {
                use super::checker_directive::{CheckerCode, CheckerStateSelection, CheckerStateType};
                let resolve = |name: &str| match initializer_storage(name, names, source, declarations)? {
                    InitializationStorage::Module(span) => Some(span),
                    _ => None,
                };
                if let CheckerCode::Lexical(name, ty, transform) = &output.code_value {
                    if let Some(span) = resolve(name) {
                        output.code_value = CheckerCode::Module(span, ty.clone(), *transform);
                        output.has_module_values = true;
                    }
                }
                for file in output.state_files.iter_mut() {
                    if let (CheckerStateSelection::Lexical(name), CheckerStateType::Scalar(_)) = (&file.selection, &file.ty) {
                        if let Some(span) = resolve(name) {
                            file.selection = CheckerStateSelection::Module(span);
                            output.has_module_values = true;
                        }
                    }
                }
            }
            #[cfg(feature = "internal-checker")]
            if self.structure.checker_ordinary_booleans.get(&ordinal)
                .is_some_and(super::checker_flow::call_free_history_boolean)
                || (matches!(self.mode,WalkMode::Callable(_))
                    && output.state_files.is_empty() && !output.has_module_values
                    && matches!(output.code_value,super::checker_directive::CheckerCode::Literal(_))
                    && ((marker.operation==super::checker_directive::CheckerOperation::Require
                        && is_candidate_retained_requirement_predicate(condition,
                        predicate.is_none()
                            || matches!(&predicate, Some(super::checker_flow::CheckerPredicate::Integer(_)))
                            // A literal Bool is still an evaluated operand. Preserve the
                            // typed occurrence when its exact value is available in both
                            // representations; runtime interpretation does not synthesize it.
                            || matches!(condition, ScalarExpression::Boolean { .. }),
                        |name| {
                        let WalkMode::Callable(callable) = &self.mode else { return (false,false); };
                        match callable.target_resolver.plain_name(name, names) {
                            Some(PlainNameIdentity::ModuleValue(_)) => (true,false),
                            Some(PlainNameIdentity::Lexical(_)) => (false,matches!(types.get(name),Some(ScalarType::F32|ScalarType::F64))),
                            _ => (false,false),
                        }
                    }))
                    || (marker.operation==super::checker_directive::CheckerOperation::Narrow
                        && predicate.is_none()
                        && is_candidate_retained_finite_float_narrow(condition,|name| {
                            let WalkMode::Callable(callable)=&self.mode else {return false;};
                            matches!(callable.target_resolver.plain_name(name,names),Some(PlainNameIdentity::Lexical(_)))
                                && matches!(types.get(name),Some(ScalarType::F32|ScalarType::F64))
                        }))))
            {
                // The ordinary checker has already type-checked this
                // condition. Retain its real operand occurrences only in
                // the supported pure tree, not authored output expressions.
                self.expression_at(condition, names, types, OccurrenceParent::Expression(ordinal),
                    OccurrenceEdge::CallArgument(0))?;
            }
            // A retained root call has consumed its signature while walking its own
            // occurrence. A non-retained call belongs only to the directive.
            let _ = self.occurrence_typing.take_call(condition);
            self.structure.checker_directives.insert(
                ordinal,
                PreparedCheckerDirective {
                    operation: marker.operation,
                    condition: expression_span(condition),
                    #[cfg(feature = "internal-checker")]
                    compact_lexical_integer: matches!(predicate, Some(super::checker_flow::CheckerPredicate::Integer(_)))
                        && super::checker_flow::IntegerComparison::from_expression(condition).is_some(),
                    predicate,
                    initializer_predicate,
                    call_signature,
                    output,
                },
            );
            return Ok(ordinal);
        }
        #[cfg(feature = "internal-checker")]
        if self.occurrence_typing.checker_directives_enabled()
            && matches!(self.mode, WalkMode::ModuleInitialization { .. })
            && matches!(edge, OccurrenceEdge::AssignmentRhs { .. }
                | OccurrenceEdge::BindingRoot { .. } | OccurrenceEdge::CallArgument(_)
                | OccurrenceEdge::FinalOutput { .. })
            && self.structure.checked_types.expressions.get(&ordinal).is_some_and(is_integer_type)
        {
            let root_ty = &self.structure.checked_types.expressions[&ordinal];
            if let Some(operand) = self.prepare_startup_integer_operand(expression, names, root_ty) {
                use super::checker_directive::{StartupIntegerOperand, StartupIntegerStep};
                // Float startup uses the observed machine for every typed argument,
                // including integer expressions with only local reads.
                let mixed_float_call = match (parent, edge) {
                    (OccurrenceParent::Expression(call), OccurrenceEdge::CallArgument(_)) =>
                        self.checked_call_signatures.get(&call).is_some_and(|signature|
                            signature.parameters.iter().any(|ty| matches!(ty,ScalarType::F32 | ScalarType::F64))),
                    _ => false,
                };
                let local_wide_unit = matches!((&self.mode,parent,edge),
                    (WalkMode::ModuleInitialization {source,..},OccurrenceParent::Expression(call),OccurrenceEdge::CallArgument(_))
                    if matches!(self.initialization_call_targets.get(&call),
                        Some(ModuleInitializationCallTarget::Direct {declaration, concrete:ConcreteCallSelection::Declaration})
                            if &declaration.source == *source)
                    && self.checked_call_signatures.get(&call).is_some_and(|signature|
                        signature.parameters.len()>2 && matches!(signature.outputs.outputs.as_slice(),
                            [result] if result.ty==ScalarType::Unit)));
                let pure_operation=operand.iter().any(|step| !matches!(step,StartupIntegerStep::Operand(..)));
                if mixed_float_call || (local_wide_unit && pure_operation)
                    || !matches!(edge, OccurrenceEdge::CallArgument(_)) || operand.iter().any(|step|
                    matches!(step, StartupIntegerStep::Operand(_, StartupIntegerOperand::Qualified(_))))
                {
                    self.structure.checker_initializer_integer_tapes.insert(ordinal, operand);
                }
            }
        }
        #[cfg(feature = "internal-checker")]
        let prepare_initializer_bool_binding = matches!(self.mode, WalkMode::ModuleInitialization { .. })
            && (matches!(edge, OccurrenceEdge::BindingRoot { .. })
                && !(parent == OccurrenceParent::Block(self.structure.root)
                    && matches!(expression, ScalarExpression::Boolean { .. } | ScalarExpression::Call { .. }))
                || matches!(edge, OccurrenceEdge::AssignmentRhs { .. } | OccurrenceEdge::FinalOutput { .. }));
        #[cfg(all(test, not(feature = "internal-checker")))]
        let prepare_initializer_bool_binding = false;
        #[cfg(feature = "internal-checker")]
        let prepare_initializer_bool_argument = matches!(self.mode, WalkMode::ModuleInitialization { .. })
            && matches!(edge, OccurrenceEdge::CallArgument(_));
        #[cfg(all(test, not(feature = "internal-checker")))]
        let prepare_initializer_bool_argument = false;
        #[cfg(any(test, feature = "internal-checker"))]
        if self.occurrence_typing.checker_directives_enabled()
            && (matches!(edge, OccurrenceEdge::Condition) || prepare_initializer_bool_binding || prepare_initializer_bool_argument)
            && self.structure.checked_types.expressions.get(&ordinal) == Some(&ScalarType::Bool)
        {
            if matches!(self.mode, WalkMode::ModuleInitialization { .. }) {
                if let Some(predicate) = self.checked_bool_initializer_predicate(expression, names, None) {
                    self.initializer_predicates.insert(ordinal, predicate);
                }
            } else if let Some(predicate) = self.checker_branch_predicate(expression, names) {
                self.structure.checker_branches.insert(ordinal, predicate);
            }
        }
        #[cfg(any(test, feature = "internal-checker"))]
        let initializer_literal_argument = matches!(edge, OccurrenceEdge::CallArgument(0 | 1))
            && matches!(self.mode, WalkMode::ModuleInitialization { .. });
        #[cfg(feature = "internal-checker")]
        let wide_typed_initializer_argument = match (&self.mode, parent, edge) {
            (WalkMode::ModuleInitialization { source, declarations },
                OccurrenceParent::Expression(call), OccurrenceEdge::CallArgument(slot))
                if slot >= 2 =>
            {
                match self.initialization_call_targets.get(&call) {
                    Some(ModuleInitializationCallTarget::Direct { declaration, concrete: ConcreteCallSelection::Declaration }) =>
                    {
                        self.checked_call_signatures.get(&call).is_some_and(|signature| {
                            if !signature.parameters.get(slot).is_some_and(is_integer_type) { return false; }
                            let outputs = signature.outputs.outputs.as_slice();
                            // A typed argument fact is not permission to run the
                            // provider. This applies to a selected dependency too.
                            if matches!(outputs,[output] if output.ty==ScalarType::Unit) { return true; }
                            if declaration.source.project!=source.project || declaration.source.package!=source.package {
                                return false;
                            }
                            if outputs.len() > 1 && outputs.iter().all(|output| is_integer_type(&output.ty)) {
                                // Record the exact typed argument. The grouped
                                // initializer independently authenticates the
                                // provider, receiving prefix, and namespace.
                                return true;
                            }
                            let [output] = outputs else { return false; };
                            (&declaration.source == *source && is_integer_type(&output.ty))
                                || (declarations.checker_proof_targets.contains(&(&declaration.source, declaration.range))
                                    && signature.parameters.iter().all(is_integer_type)
                                    && (is_integer_type(&output.ty) || matches!(&output.ty,
                                        ScalarType::Array { element, .. } if is_integer_type(element))))
                        })
                    }
                    _ => false,
                }
            }
            _ => false,
        };
        #[cfg(all(test, not(feature = "internal-checker")))]
        let wide_typed_initializer_argument = false;
        #[cfg(any(test, feature = "internal-checker"))]
        let checker_enabled = self.occurrence_typing.checker_directives_enabled();
        #[cfg(feature = "internal-checker")]
        if checker_enabled && (matches!(edge, OccurrenceEdge::CallArgument(0 | 1) | OccurrenceEdge::FinalOutput { .. }
                | OccurrenceEdge::AssignmentRhs { .. })
            || (matches!(edge, OccurrenceEdge::CallArgument(_))
                && matches!(self.mode, WalkMode::ModuleInitialization { .. })
                && self.structure.checked_types.expressions.get(&ordinal) == Some(&ScalarType::Bool)))
        {
            let atom = match expression {
                ScalarExpression::Boolean { value, .. }
                    if self.structure.checked_types.expressions.get(&ordinal) == Some(&ScalarType::Bool) =>
                    Some(BigInt::from(u8::from(*value))),
                ScalarExpression::Char { value, .. }
                    if matches!(edge, OccurrenceEdge::FinalOutput { output: 0 | 1, .. })
                        || initializer_literal_argument =>
                {
                    (self.structure.checked_types.expressions.get(&ordinal) == Some(&ScalarType::Char))
                        .then(|| BigInt::from(u32::from(*value)))
                }
                _ => None,
            };
            if let Some(atom) = atom {
                self.structure.checker_ordinary_literal_atoms.insert(ordinal, atom);
            }
        }
        #[cfg(feature = "internal-checker")]
        if checker_enabled && matches!(self.mode, WalkMode::Callable(_))
            && matches!(edge, OccurrenceEdge::FinalOutput { output: 0, .. })
            && matches!(expression, ScalarExpression::Float { .. })
            && matches!(self.structure.checked_types.expressions.get(&ordinal), Some(ScalarType::F32 | ScalarType::F64))
        {
            self.structure.checker_literal_float_outputs.insert(ordinal);
        }
        #[cfg(any(test, feature = "internal-checker"))]
        let checked_scalar_pair_argument = checker_enabled
            && matches!(self.mode, WalkMode::Callable(_))
            && (matches!(edge, OccurrenceEdge::CallArgument(1))
                || (matches!(edge, OccurrenceEdge::CallArgument(0))
                    && matches!(expression, ScalarExpression::Unary { operator: super::UnaryOperator::Negate, .. })))
            && matches!(parent, OccurrenceParent::Expression(call)
                if self.checked_call_signatures.get(&call).is_some_and(|signature| {
                    signature.parameters.len() == 2 && signature.parameters.iter().all(is_integer_type)
                        && matches!(signature.outputs.outputs.as_slice(), [output]
                            if output.ty == ScalarType::Unit || is_integer_type(&output.ty))
                }));
        #[cfg(feature = "internal-checker")]
        if checker_enabled && matches!(self.mode, WalkMode::Callable(_) | WalkMode::CallableAllocationLength(_)) {
            match expression {
                ScalarExpression::Boolean { value, .. }
                    if self.structure.checked_types.expressions.get(&ordinal) == Some(&ScalarType::Bool) => {
                        self.structure.observed_bool_literals.insert(ordinal, *value);
                    }
                _ if self.structure.checked_types.expressions.get(&ordinal).is_some_and(is_integer_type) => {
                    if let Some(value) = super::checker_flow::concrete_integer_literal(expression) {
                        self.structure.prepared_range_literals.insert(ordinal,value.into_owned());
                    }
                }
                _ => {}
            }
        }
        #[cfg(feature = "internal-checker")]
        if checker_enabled && matches!(self.mode, WalkMode::Callable(_))
            && self.structure.checked_types.expressions.get(&ordinal) == Some(&ScalarType::F32) {
            if let ScalarExpression::Float { value, .. } = expression {
                let exact = *value as f32;
                if exact.is_finite() { self.structure.projected_f32_literals.insert(ordinal, exact.to_bits()); }
            }
        }
        #[cfg(feature = "internal-checker")]
        if checker_enabled && matches!(self.mode,WalkMode::Callable(_))
            && self.structure.checked_types.expressions.get(&ordinal) == Some(&ScalarType::F64)
        {
            if let ScalarExpression::Float { value,.. } = expression {
                if value.is_finite() { self.structure.observed_f64_literals.insert(ordinal,value.to_bits()); }
            }
        }
        #[cfg(any(test, feature = "internal-checker"))]
        if checker_enabled
            && (matches!(
                edge,
                OccurrenceEdge::AssignmentRhs { .. }
                    | OccurrenceEdge::BindingRoot { .. }
                    | OccurrenceEdge::FinalOutput { .. }
            ) || (matches!(edge, OccurrenceEdge::PlaceIndex) && matches!(self.mode, WalkMode::Callable(_))
                && self.structure.checked_types.expressions.get(&ordinal) == Some(&ScalarType::U64))
                || initializer_literal_argument || wide_typed_initializer_argument || checked_scalar_pair_argument
                || (matches!(edge, OccurrenceEdge::CallArgument(0)) && matches!(self.mode, WalkMode::Callable(_))))
            && self.structure.checked_types.expressions.get(&ordinal).is_some_and(is_integer_type)
        {
            let value = if initializer_literal_argument || wide_typed_initializer_argument || checked_scalar_pair_argument
                || matches!(edge, OccurrenceEdge::FinalOutput { .. })
            {
                super::checker_flow::concrete_integer_literal(expression).map(std::borrow::Cow::into_owned)
            } else if let ScalarExpression::Integer { value, .. } = expression {
                Some(value.clone())
            } else {
                None
            };
            if let Some(value) = value {
                self.structure.checker_integer_literals.insert(ordinal, value);
            }
        }
        #[cfg(feature = "internal-checker")]
        if checker_enabled && matches!(self.mode, WalkMode::Callable(_))
            && matches!(edge, OccurrenceEdge::CallArgument(0 | 1))
            && self.structure.checked_types.expressions.get(&ordinal).is_some_and(is_integer_type)
            && !self.structure.checker_integer_literals.contains_key(&ordinal)
            && matches!(parent, OccurrenceParent::Expression(call)
                if self.checked_call_signatures.get(&call).is_some_and(|signature|
                    signature.parameters.len() <= 2
                    && (matches!(signature.outputs.outputs.as_slice(), [output] if output.ty == ScalarType::Bool)
                        || (signature.parameters.contains(&ScalarType::Bool)
                            && matches!(signature.outputs.outputs.as_slice(), [output] if output.ty == ScalarType::Unit)))))
        {
            if let Some(literal) = super::checker_flow::concrete_integer_literal(expression) {
                self.structure.checker_ordinary_call_integer_literals.insert(ordinal, literal.into_owned());
            }
        }
        if matches!(&self.mode, WalkMode::ModuleInitialization { .. })
            && matches!(expression, ScalarExpression::Utf8 { .. })
            && matches!(edge, OccurrenceEdge::CallArgument(_))
            && matches!(self.structure.checked_types.expressions.get(&ordinal), Some(ScalarType::Struct(_)))
        {
            self.structure.initializer_static_utf8.insert(ordinal);
        }
        if let Some(folded) = self.occurrence_typing.take_folded_expression(expression) {
            debug_assert_eq!(edge, OccurrenceEdge::UnaryOperand);
            self.structure.folded_expressions.insert(ordinal, folded);
        }
        if let (ScalarExpression::Name { name, .. }, PlainNameFacts::Prepared(identities)) =
            (expression, &mut self.plain_names)
        {
            self.occurrences[ordinal.0].requires_plain_name = true;
            let resolver = match &self.mode {
                WalkMode::Callable(callable) => callable.target_resolver,
                WalkMode::CallableAllocationLength(resolver) => *resolver,
                _ => unreachable!("plain name facts are owned by a prepared callable"),
            };
            let identity = resolver.plain_name(name, names);
            if let Some(identity) = identity {
                if let PlainNameIdentity::ModuleValue(target) = &identity {
                    #[cfg(feature = "internal-checker")]
                    if census_callable {
                        self.structure.prepared_callable_value_uses.insert(ordinal,
                            resolver.declarations.prepare_callable_value(target.clone(),name));
                    }
                    if typed_callable {
                        self.callable_escapes.insert(target.clone());
                    }
                    Self::storage_use(&mut self.structure, resolver.declarations, &target.source,
                        name, ordinal, ModuleStorageRole::value(parent, edge));
                }
                identities.insert(ordinal, identity);
            }
        }
        if let (ScalarExpression::Contextual { binding, .. }, PlainNameFacts::Prepared(identities)) =
            (expression, &mut self.plain_names)
        {
            #[cfg(any(test, feature = "internal-checker"))]
            self.structure.checker_contextual_occurrences.insert(ordinal);
            self.occurrences[ordinal.0].requires_plain_name = true;
            identities.insert(ordinal, PlainNameIdentity::Lexical(binding.clone()));
        }
        if let (
            ScalarExpression::Name { name, .. },
            WalkMode::ModuleInitialization {
                source,
                declarations,
            },
        ) = (expression, &self.mode)
        {
            self.occurrences[ordinal.0].requires_plain_name = true;
            let identity = if name == "null" {
                Some(InitializationName::Null)
            } else {
                initializer_storage(name, names, source, declarations)
                    .map(InitializationName::Storage)
            };
            if let Some(identity) = identity {
                if let InitializationName::Storage(InitializationStorage::Module(span)) = identity {
                    #[cfg(feature = "internal-checker")]
                    if census_callable {
                        self.structure.prepared_callable_value_uses.insert(ordinal,
                            declarations.prepare_callable_value(SourceSpan::new((*source).clone(), span),name));
                    }
                    if typed_callable {
                        self.callable_escapes.insert(SourceSpan::new((*source).clone(), span));
                    }
                    Self::storage_use(&mut self.structure, declarations, source, name, ordinal,
                        ModuleStorageRole::value(parent, edge));
                }
                self.initialization_identities.names.insert(ordinal, identity);
            }
        }
        if let (ScalarExpression::Member { receiver, .. }, MemberFacts::Prepared(identities)) =
            (expression, &mut self.members)
        {
            let resolver = match &self.mode {
                WalkMode::Callable(callable) => callable.target_resolver,
                WalkMode::CallableAllocationLength(resolver) => *resolver,
                _ => unreachable!("member facts are owned by a prepared callable"),
            };
            let lexical = names.get(receiver).filter(|binding| {
                !binding.introduced_by_assignment
                    || !resolver.declarations.has_value(resolver.source, receiver)
            });
            let selection = self.occurrence_typing.take_member(expression);
            match &selection {
                #[cfg(feature = "internal-checker")]
                Some(CheckedMember::Enum { enumeration,tag }) if self.structure.checked_types.expressions.get(&ordinal)
                    .is_some_and(|ty| matches!(ty,ScalarType::Enum(id) if id==enumeration)) => {
                    self.structure.observed_enum_tags.insert(ordinal,(enumeration.clone(),*tag));
                }
                Some(CheckedMember::Module(target)) => {
                    let ScalarExpression::Member { name, .. } = expression else {
                        unreachable!("prepared member occurrence");
                    };
                    #[cfg(feature = "internal-checker")]
                    if census_callable {
                        if let Some(span) = resolver.declarations.value_token(target, name) {
                            self.structure.prepared_callable_value_uses.insert(ordinal,
                                resolver.declarations.prepare_callable_value(SourceSpan::new(target.clone(), span),name));
                        }
                    }
                    if typed_callable {
                        if let Some(span) = resolver.declarations.value_token(target, name) {
                            self.callable_escapes.insert(SourceSpan::new(target.clone(), span));
                        }
                    }
                    Self::storage_use(&mut self.structure, resolver.declarations, target, name,
                        ordinal, ModuleStorageRole::value(parent, edge));
                }
                Some(CheckedMember::DirectField(_) | CheckedMember::RawPointerField(_)) if lexical.is_none() =>
                    Self::storage_use(&mut self.structure, resolver.declarations, resolver.source, receiver,
                        ordinal, ModuleStorageRole::Project),
                _ => {}
            }
            let identity = match (selection, lexical) {
                (Some(CheckedMember::DirectField(field)), Some(binding)) => {
                    Some(PreparedMemberIdentity::Lexical {
                        binding: binding.reference_id(resolver.source, resolver.function_span),
                        field,
                    })
                }
                (Some(CheckedMember::DirectField(field)), None) => {
                    let module_field = resolver.declarations.binding(resolver.source, receiver)
                        .filter(|(_, ty)| matches!(ty, ScalarType::Struct(id) if id == &field.structure))
                        .map(|(span, _)| PreparedMemberIdentity::ModuleDirect {
                            declaration: SourceSpan::new(resolver.source.clone(), span),
                            field,
                        });
                    Some(module_field.unwrap_or(PreparedMemberIdentity::Other))
                }
                (Some(_), _) => Some(PreparedMemberIdentity::Other),
                (None, _) => None,
            };
            if let Some(identity) = identity {
                identities.insert(ordinal, identity);
            }
        }
        if let (
            ScalarExpression::Member {
                receiver,
                name,
                name_span,
                ..
            },
            WalkMode::ModuleInitialization {
                source,
                declarations,
            },
        ) = (expression, &self.mode)
        {
            self.occurrences[ordinal.0].initializer_member =
                InitializerMemberRequirement::Token(*name_span);
            let selection = self.occurrence_typing.take_member(expression);
            let identity = match selection {
                Some(
                    CheckedMember::DirectField(ref field)
                    | CheckedMember::RawPointerField(ref field),
                ) => initializer_storage(receiver, names, source, declarations).map(|storage| {
                    InitializationMember::Field {
                        receiver: storage,
                        receiver_name: receiver.clone(),
                        field: field.clone(),
                        through_raw_pointer: matches!(
                            selection,
                            Some(CheckedMember::RawPointerField(_))
                        ),
                    }
                }),
                Some(CheckedMember::Module(target)) => declarations
                    .value_token(source, receiver)
                    .and_then(|qualifier| {
                        declarations.value_token(&target, name).map(|token| {
                            InitializationMember::Module {
                                qualifier,
                                declaration: SourceSpan::new(target, token),
                                name: name.clone(),
                            }
                        })
                    }),
                Some(CheckedMember::Enum { enumeration, tag }) => {
                    Some(InitializationMember::Enum { enumeration, tag })
                }
                None => None,
            };
            if let Some(identity) = identity {
                match &identity {
                    InitializationMember::Module { declaration, .. } => Self::storage_use(
                        &mut self.structure, declarations, &declaration.source, name, ordinal,
                        ModuleStorageRole::value(parent, edge)),
                    InitializationMember::Field { receiver: InitializationStorage::Module(_), .. } =>
                        Self::storage_use(&mut self.structure, declarations, source, receiver, ordinal,
                            ModuleStorageRole::Project),
                    _ => {}
                }
                #[cfg(feature = "internal-checker")]
                if census_callable {
                    if let InitializationMember::Module { declaration, .. } = &identity {
                        self.structure.prepared_callable_value_uses.insert(ordinal,
                            declarations.prepare_callable_value(declaration.clone(),name));
                    }
                }
                if typed_callable {
                    if let InitializationMember::Module { declaration, .. } = &identity {
                        self.callable_escapes.insert(declaration.clone());
                    }
                }
                self.initialization_identities
                    .members
                    .insert(ordinal, identity);
            }
        }
        #[cfg(feature = "internal-checker")]
        if checker_enabled && matches!(self.mode, WalkMode::Callable(_))
            && matches!(edge, OccurrenceEdge::FinalOutput { .. } | OccurrenceEdge::AssignmentRhs { .. })
            && self.structure.checked_types.expressions.get(&ordinal) == Some(&ScalarType::Bool)
        {
            // A typed comparison against a literal may be a returned or
            // assigned Bool without itself creating a branch node.
            if let Some(predicate @ super::checker_flow::CheckerPredicate::Integer(_)) =
                self.checker_branch_predicate(expression, names)
            {
                self.structure.checker_simple_bool_values.insert(ordinal, predicate);
            }
        }
        self.expression_children(expression, names, types, ordinal, initializer_statement)?;
        #[cfg(feature = "internal-checker")]
        if checker_enabled && matches!(self.mode, WalkMode::Callable(_))
            && matches!(edge, OccurrenceEdge::AssignmentRhs { .. } | OccurrenceEdge::FinalOutput { .. })
        {
            if let Some(recipe) = self.exact_integer_value_recipe(ordinal, expression) {
                self.structure.checker_exact_integer_values.insert(ordinal, recipe);
            }
        }
        #[cfg(feature = "internal-checker")]
        if checker_enabled && matches!(edge, OccurrenceEdge::Condition) {
            if let Some(compound) = self.ordinary_compound(expression, names, Some(ordinal)) {
                let (has_call, nodes) = compound.call_guard_shape();
                if has_call { self.structure.checker_ordinary_call_guards.insert(ordinal, nodes); }
                self.structure.checker_ordinary_booleans.insert(ordinal, compound);
            } else if let Some(comparison) = self.ordinary_integer_comparison(expression, names, Some(ordinal), false) {
                self.structure.checker_ordinary_integer_comparisons.insert(ordinal, comparison);
            }
        }
        #[cfg(feature = "internal-checker")]
        if checker_enabled && matches!(self.mode, WalkMode::Callable(_))
            && matches!(edge, OccurrenceEdge::FinalOutput { .. } | OccurrenceEdge::AssignmentRhs { .. })
        {
            if let Some(operation) = self.record_integer_operation(ordinal, expression) {
                if matches!(edge, OccurrenceEdge::FinalOutput { .. }) {
                    self.structure.checker_integer_final_operations.insert(ordinal, operation);
                } else {
                    self.structure.checker_integer_assignment_operations.insert(ordinal, operation);
                }
            }
            if self.structure.checked_types.expressions.get(&ordinal) == Some(&ScalarType::Bool) {
                if let Some(compound) = self.ordinary_compound(expression, names, Some(ordinal)) {
                    if !compound.call_guard_shape().0 {
                        self.structure.checker_ordinary_booleans.insert(ordinal, compound);
                    }
                } else if let Some(comparison) = self.ordinary_integer_comparison(expression, names, Some(ordinal), false) {
                    self.structure.checker_ordinary_integer_comparisons.insert(ordinal, comparison);
                }
            }
        }
        #[cfg(feature = "internal-checker")]
        if checker_enabled && matches!(self.mode, WalkMode::Callable(_))
            && matches!(edge, OccurrenceEdge::CallArgument(0))
        {
            if let OccurrenceParent::Expression(call) = parent {
                let unit_or_integer_self = self.structure.checker_direct_targets.contains_key(&call)
                    && self.checked_call_signatures.get(&call).is_some_and(|signature| {
                        matches!(signature.parameters.as_slice(), [parameter] if is_integer_type(parameter))
                            && matches!(signature.outputs.outputs.as_slice(), [output]
                                if output.ty == ScalarType::Unit || (is_integer_type(&output.ty)
                                    && matches!(expression, ScalarExpression::Binary { operator: super::BinaryOperator::Subtract, .. })
                                    && self.is_checked_integer_self_call(call)))
                    });
                if unit_or_integer_self {
                    self.record_integer_call_subtraction(ordinal, expression);
                }
            }
        }
        Ok(ordinal)
    }
    #[cfg(feature = "internal-checker")]
    fn simple_integer_operation<'syntax>(
        &self, ordinal: OccurrenceOrdinal, expression: &'syntax ScalarExpression, allow_finite: bool,
    ) -> Option<(BinaryOperator, [(OccurrenceOrdinal, Option<std::borrow::Cow<'syntax, BigInt>>); 2])> {
        self.simple_integer_operation_with_context(ordinal, expression, allow_finite, false)
    }

    #[cfg(feature = "internal-checker")]
    fn simple_integer_operation_with_context<'syntax>(
        &self, ordinal: OccurrenceOrdinal, expression: &'syntax ScalarExpression,
        allow_finite: bool, allow_contextual: bool,
    ) -> Option<(BinaryOperator, [(OccurrenceOrdinal, Option<std::borrow::Cow<'syntax, BigInt>>); 2])> {
        let ScalarExpression::Binary { operator, left, right, .. } = expression else { return None; };
        if !(matches!(operator, BinaryOperator::Add | BinaryOperator::WrappingAdd | BinaryOperator::Subtract)
            || allow_finite && matches!(operator, BinaryOperator::Multiply | BinaryOperator::Divide | BinaryOperator::Remainder))
        {
            return None;
        }
        let parent = OccurrenceParent::Expression(ordinal);
        let OccurrenceNode::Expression(left_ordinal) = self.structure.edges.get(&(parent, OccurrenceEdge::BinaryLeft))?
            else { return None; };
        let OccurrenceNode::Expression(right_ordinal) = self.structure.edges.get(&(parent, OccurrenceEdge::BinaryRight))?
            else { return None; };
        let ty = self.structure.checked_types.expressions.get(&ordinal).filter(|ty| is_integer_type(ty))?;
        let checked = |child, value: &'syntax ScalarExpression| {
            if self.structure.checked_types.expressions.get(&child) != Some(ty) { return None; }
            let literal = super::checker_flow::concrete_integer_literal(value);
            if let Some(literal) = &literal {
                if !super::typecheck::integer_literal_fits_type(literal, ty) { return None; }
            } else if !matches!(value, ScalarExpression::Name { .. })
                && !(allow_contextual && matches!(value, ScalarExpression::Contextual { .. }))
            {
                return None;
            }
            Some((child, literal))
        };
        Some((operator.clone(), [checked(*left_ordinal, left.as_ref())?, checked(*right_ordinal, right.as_ref())?]))
    }

    #[cfg(feature = "internal-checker")]
    fn exact_integer_value_recipe(
        &self, root: OccurrenceOrdinal, expression: &ScalarExpression,
    ) -> Option<Vec<CheckerExactIntegerStep>> {
        use CheckerExactIntegerStep as Step;
        if !matches!(expression, ScalarExpression::Binary { .. }
            | ScalarExpression::Unary { operator: super::UnaryOperator::Negate, .. })
        {
            return None;
        }
        let structure = &self.structure;
        let ty = structure.checked_types.expressions.get(&root).filter(|ty| is_integer_type(ty))?;
        let mut tape = Vec::new();
        let mut pending = vec![(root, expression, false)];
        while let Some((at, node, visited)) = pending.pop() {
            if structure.checked_types.expressions.get(&at) != Some(ty)
                || structure.checker_contextual_occurrences.contains(&at)
            {
                return None;
            }
            let operand = |edge| match structure.edges.get(&(OccurrenceParent::Expression(at), edge))? {
                OccurrenceNode::Expression(ordinal) => Some(*ordinal),
                _ => None,
            };
            match node {
                ScalarExpression::Binary { operator, .. } if visited => tape.push(Step::Apply(operator.clone())),
                ScalarExpression::Binary { left, right, .. } => pending.extend([
                    (at, node, true),
                    (operand(OccurrenceEdge::BinaryRight)?, right.as_ref(), false),
                    (operand(OccurrenceEdge::BinaryLeft)?, left.as_ref(), false),
                ]),
                ScalarExpression::Unary { operator: super::UnaryOperator::Negate, operand: input, .. }
                    if !matches!(input.as_ref(), ScalarExpression::Integer { .. }) =>
                {
                    if visited { tape.push(Step::Negate); }
                    else { pending.extend([(at, node, true), (operand(OccurrenceEdge::UnaryOperand)?, input.as_ref(), false)]); }
                }
                ScalarExpression::Name { .. } => tape.push(Step::Local(at)),
                _ => {
                    let literal = super::checker_flow::concrete_integer_literal(node)?;
                    if !super::typecheck::integer_literal_fits_type(&literal, ty) { return None; }
                    tape.push(Step::Literal(literal.into_owned()));
                }
            }
        }
        Some(tape)
    }

    #[cfg(feature = "internal-checker")]
    fn record_integer_operation(
        &mut self, ordinal: OccurrenceOrdinal, expression: &ScalarExpression,
    ) -> Option<(BinaryOperator, [OccurrenceOrdinal; 2])> {
        let (operator, [left, right]) = self.simple_integer_operation(ordinal, expression, false)?;
        let ordinals = [left.0, right.0];
        for (child, literal) in [left, right] {
            if let Some(literal) = literal {
                self.structure.checker_integer_literals.insert(child, literal.into_owned());
            }
        }
        Some((operator, ordinals))
    }

    #[cfg(feature = "internal-checker")]
    fn ordinary_integer_local(
        &self, source: OccurrenceOrdinal, expression: &ScalarExpression, ty: &ScalarType,
        names: &HashMap<OccurrenceOrdinal, PlainNameIdentity>,
    ) -> Option<CheckerOrdinaryScalarLocalKind> {
        let lexical = |ordinal| matches!(names.get(&ordinal), Some(PlainNameIdentity::Lexical(_)));
        if lexical(source) && (!matches!(expression, ScalarExpression::Contextual { .. }) || *ty == ScalarType::Bool) {
            return Some(CheckerOrdinaryScalarLocalKind::Copy);
        }
        if matches!(self.conditionals.get(&source), Some(ConditionalRegion::Value { .. })) {
            return Some(CheckerOrdinaryScalarLocalKind::Conditional);
        }
        if *ty == ScalarType::Bool {
            if let ScalarExpression::Boolean { value, .. } = expression {
                return Some(CheckerOrdinaryScalarLocalKind::BoolLiteral(*value));
            }
            if let Some(comparison) = self.prepared_lexical_comparison(expression, source, names) {
                return Some(CheckerOrdinaryScalarLocalKind::BoolComparison(comparison));
            }
            return self.ordinary_bool_call(expression, source).map(CheckerOrdinaryScalarLocalKind::BoolCall);
        }
        let (operator, [left, right]) = self.simple_integer_operation(source, expression, true)?;
        // Extended operators may have exact typed lexical operands
        // (for example, two aliases or a constant read from a local).
        // The transfer, not syntactic literal count, checks its authority.
        let typed = |(ordinal, literal): (_, Option<std::borrow::Cow<'_, BigInt>>)| {
            if let Some(literal) = literal {
                Some(CheckerOrdinaryIntegerOperand::Literal(literal.into_owned()))
            } else {
                lexical(ordinal).then_some(CheckerOrdinaryIntegerOperand::Lexical(ordinal))
            }
        };
        Some(CheckerOrdinaryScalarLocalKind::Arithmetic { operator, operands: [typed(left)?, typed(right)?] })
    }

    #[cfg(feature = "internal-checker")]
    fn is_checked_integer_self_call(&self, call: OccurrenceOrdinal) -> bool {
        let WalkMode::Callable(callable) = &self.mode else { return false; };
        let Some(span) = self.occurrences.get(call.0).map(|occurrence| occurrence.span) else { return false; };
        let Some(site) = callable.site_by_span.get(&CallSiteSpan(span)).and_then(|index| callable.sites.get(*index))
            else { return false; };
        matches!(&site.target, ResolvedCallTarget::ModuleCallable {
            source, declaration_span, concrete: ConcreteCallSelection::Declaration,
        } if source == callable.target_resolver.source && *declaration_span == callable.checker_name_span)
    }

    #[cfg(feature = "internal-checker")]
    fn record_integer_call_subtraction(&mut self, ordinal: OccurrenceOrdinal, expression: &ScalarExpression) {
        let ScalarExpression::Binary { operator: super::BinaryOperator::Subtract, left, right, .. } = expression
            else { return; };
        if !matches!(left.as_ref(), ScalarExpression::Name { .. }) {
            return;
        }
        let ScalarExpression::Integer { value, .. } = right.as_ref() else { return; };
        if value.sign() != num_bigint::Sign::Plus {
            return;
        }
        let parent = OccurrenceParent::Expression(ordinal);
        let Some(OccurrenceNode::Expression(left)) = self.structure.edges.get(&(parent, OccurrenceEdge::BinaryLeft)) else { return; };
        let Some(OccurrenceNode::Expression(right)) = self.structure.edges.get(&(parent, OccurrenceEdge::BinaryRight)) else { return; };
        let Some(ty) = self.structure.checked_types.expressions.get(&ordinal) else { return; };
        if self.structure.checked_types.expressions.get(left) == Some(ty)
            && self.structure.checked_types.expressions.get(right) == Some(ty)
            && super::typecheck::integer_literal_fits_type(value, ty)
        {
            self.structure.checker_integer_call_subtractions.insert(ordinal, (*left, value.clone()));
        }
    }

}

impl CallableTargetResolver<'_> {
    fn plain_name(
        &self,
        name: &str,
        names: &BTreeMap<String, WalkBinding>,
    ) -> Option<PlainNameIdentity> {
        if name == "null" {
            Some(PlainNameIdentity::Null)
        } else {
            let module = || self.declarations.value_token(self.source, name);
            match names.get(name) {
                Some(binding) if !binding.introduced_by_assignment => {
                    Some(PlainNameIdentity::Lexical(
                        binding.reference_id(self.source, self.function_span),
                    ))
                }
                binding => match module() {
                    Some(span) => Some(PlainNameIdentity::ModuleValue(SourceSpan::new(
                        self.source.clone(),
                        span,
                    ))),
                    None => binding.map(|binding| {
                        PlainNameIdentity::Lexical(
                            binding.reference_id(self.source, self.function_span),
                        )
                    }),
                },
            }
        }
    }

    fn resolve(
        &self,
        expression: &ScalarExpression,
        names: &BTreeMap<String, WalkBinding>,
        types: &BTreeMap<String, ScalarType>,
        signature: Option<&CheckedCallSignature>,
        #[cfg(any(test, feature = "internal-checker"))] ordinary_origin: Option<&mut Option<(usize, usize)>>,
    ) -> Result<(ResolvedCallTarget, bool), ReferenceAnalysisError> {
        let ScalarExpression::Call {
            receiver,
            receiver_span,
            name,
            span,
            ..
        } = expression
        else {
            unreachable!("callable registration requires a call occurrence")
        };
        let missing = || missing_call_target(self.source, *span);
        let mut declared_unsafe = false;
        let target = if receiver.as_deref() == Some("core") {
            CoreOperationId::from_name(name).map(ResolvedCallTarget::Core)
        } else if let Some(binding) = receiver.is_none().then(|| names.get(name)).flatten() {
            Some(ResolvedCallTarget::LocalCallable(
                binding.reference_id(self.source, self.function_span),
            ))
        } else if let Some((binding_name, receiver_type)) = receiver
            .as_ref()
            .and_then(|binding| Some((binding, types.get(binding)?)))
        {
            let field = self
                .declarations
                .field(receiver_type, name)
                .ok_or_else(missing)?;
            let binding = names.get(binding_name).ok_or_else(missing)?;
            let receiver_span = receiver_span.ok_or_else(missing)?;
            Some(ResolvedCallTarget::CallableField {
                receiver_place: ReferencePlaceId {
                    source: self.source.clone(),
                    function_span: self.function_span,
                    declaration_span: binding.declaration_span,
                    block_span: binding.block_span,
                    binding: binding.reference_id(self.source, self.function_span),
                    projections: Vec::new(),
                    place: ScalarPlace::Name {
                        name: binding_name.clone(),
                        span: receiver_span,
                    },
                },
                field: field.id.clone(),
            })
        } else {
            self.declarations
                .callable(self.source, receiver.as_deref(), name)
                .and_then(|declaration| match declaration {
                    CallDeclaration::Function(
                        source,
                        declaration_span,
                        CallFunctionKind::Overload,
                        origin,
                    ) => Some(ResolvedCallTarget::ModuleCallable {
                        source: source.clone(),
                        declaration_span,
                        concrete: ConcreteCallSelection::Overload(
                            checked_overload_selection(signature, origin)?.clone(),
                        ),
                    }),
                    #[cfg(any(test, feature = "internal-checker"))]
                    CallDeclaration::Function(source, declaration_span, CallFunctionKind::Ordinary, origin) => {
                        if let Some(ordinary_origin) = ordinary_origin {
                            *ordinary_origin = Some(origin);
                        }
                        Some(ResolvedCallTarget::ModuleCallable {
                            source: source.clone(),
                            declaration_span,
                            concrete: ConcreteCallSelection::Declaration,
                        })
                    }
                    CallDeclaration::Function(source, declaration_span, _, _)
                    | CallDeclaration::Binding(source, declaration_span) => {
                        Some(ResolvedCallTarget::ModuleCallable {
                            source: source.clone(),
                            declaration_span,
                            concrete: ConcreteCallSelection::Declaration,
                        })
                    }
                    CallDeclaration::Extern(source, declaration) => {
                        declared_unsafe = declaration.unsafe_marker;
                        Some(ResolvedCallTarget::ExternCallable {
                            source: source.clone(),
                            declaration_span: declaration.name_span,
                        })
                    }
                })
        };
        target.map(|target| (target, declared_unsafe)).ok_or_else(missing)
    }
}

impl CallableWalk<'_> {
    fn register_call(
        &mut self,
        ordinal: OccurrenceOrdinal,
        expression: &ScalarExpression,
        names: &BTreeMap<String, WalkBinding>,
        types: &BTreeMap<String, ScalarType>,
        signature: Option<&CheckedCallSignature>,
        reserve_legacy: bool,
        #[cfg(any(test, feature = "internal-checker"))] ordinary_origin: Option<&mut Option<(usize, usize)>>,
    ) -> Result<(), ReferenceAnalysisError> {
        use std::collections::btree_map::Entry;

        let (target, declared_unsafe) = self
            .target_resolver
            .resolve(expression, names, types, signature, #[cfg(any(test, feature = "internal-checker"))] ordinary_origin)?;
        if declared_unsafe {
            self.declared_unsafe_calls.insert(ordinal.0);
        }
        let span = expression_span(expression);
        let source = self.target_resolver.source;
        #[cfg(feature = "internal-checker")]
        self.target_resolver.declarations.record_nested_proof_use(source, &target, Some(span));
        let site_index = match self.site_by_span.entry(CallSiteSpan(span)) {
            Entry::Occupied(entry) => {
                let index = *entry.get();
                if self.sites[index].target != target {
                    return Err(missing_call_target(source, span));
                }
                index
            }
            Entry::Vacant(entry) => {
                let index = self.sites.len();
                self.sites.push(ResolvedCallSite {
                    source_span: SourceSpan::new(source.clone(), span),
                    target,
                });
                entry.insert(index);
                index
            }
        };
        if reserve_legacy
            && matches!(
                self.sites[site_index].target,
                ResolvedCallTarget::ModuleCallable {
                    concrete: ConcreteCallSelection::Overload(_),
                    ..
                }
            )
        {
            self.overload_reservation_sites.push(CallOccurrence {
                ordinal,
                site: site_index,
            });
        }
        self.call_occurrences.push(CallOccurrence {
            ordinal,
            site: site_index,
        });
        Ok(())
    }
}

fn missing_call_target(source: &SourceIdentity, span: ByteSpan) -> ReferenceAnalysisError {
    ReferenceAnalysisError::MissingContext {
        source_span: SourceSpan::new(source.clone(), span),
        reason: ReferenceAnalysisErrorReason::MissingResolvedCallTarget,
    }
}

fn checked_overload_selection(
    signature: Option<&CheckedCallSignature>,
    origin: (usize, usize),
) -> Option<&ScalarOverloadSelection> {
    signature
        .filter(|row| row.overload_origin == Some(origin))?
        .overload
        .as_ref()
}

fn initialization_call_target(
    source: &SourceIdentity,
    declarations: &CallDeclarationIndex<'_>,
    expression: &ScalarExpression,
    names: &BTreeMap<String, WalkBinding>,
    types: &BTreeMap<String, ScalarType>,
    signature: Option<&CheckedCallSignature>,
    #[cfg(any(test, feature = "internal-checker"))] ordinary_origin: Option<&mut Option<(usize, usize)>>,
) -> Result<ModuleInitializationCallTarget, ReferenceAnalysisError> {
    use ModuleInitializationCallTarget as Target;
    let ScalarExpression::Call {
        receiver,
        name,
        span,
        type_arguments,
        ..
    } = expression
    else {
        unreachable!("initialization call registration requires a call occurrence")
    };
    let missing = || missing_call_target(source, *span);
    if receiver.as_deref() == Some("core") {
        return CoreOperationId::from_name(name)
            .map(Target::Core)
            .ok_or_else(missing);
    }
    if let Some(receiver) = receiver {
        let binding = match names.get(receiver) {
            Some(binding) => types.get(receiver).map(|ty| (binding.declaration_span, ty)),
            None => declarations.binding(source, receiver),
        };
        if let Some((span, ty @ ScalarType::Struct(_))) = binding {
            let field = declarations.field(ty, name).ok_or_else(missing)?;
            return Ok(Target::CallableField {
                receiver: SourceSpan::new(source.clone(), span),
                field: field.id.clone(),
            });
        }
    } else if let Some(binding) = names.get(name) {
        return Ok(Target::CallableBinding(SourceSpan::new(
            source.clone(),
            binding.declaration_span,
        )));
    }
    Ok(
        match declarations
            .callable(source, receiver.as_deref(), name)
            .ok_or_else(missing)?
        {
            CallDeclaration::Function(source, span, kind, origin) => {
                let declaration = SourceSpan::new(source.clone(), span);
                match kind {
                    CallFunctionKind::Generic => Target::Generic {
                        declaration,
                        type_arguments: type_arguments
                            .iter()
                            .map(|argument| argument.ty.clone())
                            .collect(),
                    },
                    CallFunctionKind::Ordinary => {
                        #[cfg(any(test, feature = "internal-checker"))]
                        if let Some(ordinary_origin) = ordinary_origin {
                            *ordinary_origin = Some(origin);
                        }
                        Target::Direct {
                            declaration,
                            concrete: ConcreteCallSelection::Declaration,
                        }
                    }
                    CallFunctionKind::Overload => Target::Direct {
                        declaration,
                        concrete: ConcreteCallSelection::Overload(
                            checked_overload_selection(signature, origin)
                                .cloned()
                                .ok_or_else(missing)?,
                        ),
                    },
                }
            }
            CallDeclaration::Binding(source, span) => {
                Target::CallableBinding(SourceSpan::new(source.clone(), span))
            }
            CallDeclaration::Extern(source, declaration) => {
                Target::Extern(SourceSpan::new(source.clone(), declaration.name_span))
            }
        },
    )
}

impl StructuralWalker<'_, '_> {
    #[cfg(feature = "internal-checker")]
    fn record_named_nested_scalar_route(&mut self, call: OccurrenceOrdinal, unit_call: bool) {
        let WalkMode::Callable(walk) = &mut self.mode else { return; };
        let Some(caller) = &mut walk.checker_scalar_route else { return; };
        // Scalar frames still transfer only bound scalar results. Ordinary
        // executable Unit delegation belongs to closed Unit frames.
        if unit_call && (!caller.unit
            || self.structure.checked_types.expressions.get(&call) != Some(&ScalarType::Unit))
        {
            return;
        }
        let Some(&callee) = self.structure.checker_direct_targets.get(&call) else { return; };
        let declarations = walk.target_resolver.declarations;
        if caller.owner.0 != callee.0 {
            let Some(site) = walk.call_occurrences.binary_search_by_key(&call.0, |entry| entry.ordinal.0)
                .ok().and_then(|index| walk.sites.get(walk.call_occurrences[index].site)) else { return; };
            let ResolvedCallTarget::ModuleCallable { source, declaration_span, .. } = &site.target else { return; };
            let caller_source = walk.target_resolver.source;
            if caller_source.project != source.project || caller_source.package != source.package { return; }
            if !unit_call && !declarations.nested_proof_watch.get(&(source, *declaration_span))
                .is_some_and(|watch| watch.qualified_scalar && watch.declaration == callee) { return; }
        }
        let mut work = declarations.nested_scalar_work.get();
        if super::checker_flow::charge_call_work(&mut work, 1).is_some() {
            caller.callees.push(callee);
        } else {
            declarations.nested_scalar_routes.borrow_mut().exhausted = true;
        }
        declarations.nested_scalar_work.set(work);
    }

    fn expression_children(
        &mut self,
        expression: &ScalarExpression,
        names: &BTreeMap<String, WalkBinding>,
        types: &BTreeMap<String, ScalarType>,
        ordinal: OccurrenceOrdinal,
        initializer_statement: bool,
    ) -> Result<(), ReferenceAnalysisError> {
        let parent = OccurrenceParent::Expression(ordinal);
        match expression {
            ScalarExpression::Call { arguments, .. } => {
                if let Some(signature) = self.occurrence_typing.take_call(expression) {
                    self.checked_call_signatures.insert(ordinal, signature);
                }
                match &mut self.mode {
                    WalkMode::Callable(callable) => {
                        #[cfg(any(test, feature = "internal-checker"))]
                        let mut ordinary_origin = None;
                        callable.register_call(
                            ordinal,
                            expression,
                            names,
                            types,
                            self.checked_call_signatures.get(&ordinal),
                            self.reserve_legacy_occurrences[ordinal.0],
                            #[cfg(any(test, feature = "internal-checker"))]
                            self.occurrence_typing.checker_directives_enabled().then_some(&mut ordinary_origin),
                        )?;
                        #[cfg(any(test, feature = "internal-checker"))]
                        if let Some(origin) = ordinary_origin {
                            self.structure.checker_direct_targets.insert(ordinal, origin);
                        }
                    }
                    WalkMode::CallableAllocationLength(resolver) => {
                        let (target, _) = resolver.resolve(
                            expression,
                            names,
                            types,
                            self.checked_call_signatures.get(&ordinal),
                            #[cfg(any(test, feature = "internal-checker"))]
                            None,
                        )?;
                        #[cfg(feature = "internal-checker")]
                        resolver.declarations.record_nested_proof_use(resolver.source, &target, None);
                        self.structural_calls.push(ordinal);
                        assert!(self
                            .allocation_length_call_targets
                            .insert(ordinal, target)
                            .is_none());
                    }
                    WalkMode::ModuleInitialization {
                        source,
                        declarations,
                    } => {
                        #[cfg(any(test, feature = "internal-checker"))]
                        let mut ordinary_origin = None;
                        let target = initialization_call_target(
                            source,
                            declarations,
                            expression,
                            names,
                            types,
                            self.checked_call_signatures.get(&ordinal),
                            #[cfg(any(test, feature = "internal-checker"))]
                            self.occurrence_typing.checker_directives_enabled().then_some(&mut ordinary_origin),
                        )?;
                        #[cfg(any(test, feature = "internal-checker"))]
                        if let Some(origin) = ordinary_origin {
                            self.structure.checker_direct_targets.insert(ordinal, origin);
                        }
                        if self.reserve_legacy_occurrences[ordinal.0]
                            && matches!(
                                target,
                                ModuleInitializationCallTarget::Generic { .. }
                                    | ModuleInitializationCallTarget::Direct {
                                        concrete: ConcreteCallSelection::Overload(_),
                                        ..
                                    }
                            )
                        {
                            let unqualified =
                                matches!(expression, ScalarExpression::Call { receiver: None, .. });
                            self.initialization_reservations.push((
                                self.initialization_item,
                                ordinal,
                                unqualified,
                            ));
                        }
                        if let ModuleInitializationCallTarget::CallableField { receiver, .. } = &target {
                            self.structure.module_storage_uses.entry(receiver.clone()).or_default()
                                .push((ordinal, ModuleStorageRole::CallableReceiver));
                        }
                        self.structural_calls.push(ordinal);
                        assert!(self
                            .initialization_call_targets
                            .insert(ordinal, target)
                            .is_none());
                    }
                    WalkMode::StructuralOnly => {
                        self.structural_calls.push(ordinal);
                    }
                }
                let immediate = initializer_statement
                    && matches!(arguments.as_slice(), [ScalarExpression::Call { .. }]);
                for (position, argument) in arguments.iter().enumerate() {
                    let argument = self.expression_at(
                        argument,
                        names,
                        types,
                        parent,
                        OccurrenceEdge::CallArgument(position),
                    )?;
                    if immediate {
                        self.structure.initializer_immediate.insert(ordinal, argument);
                    }
                }
            }
            ScalarExpression::Binary {
                operator,
                left,
                right,
                ..
            } => {
                let left =
                    self.expression_at(left, names, types, parent, OccurrenceEdge::BinaryLeft)?;
                let right =
                    self.expression_at(right, names, types, parent, OccurrenceEdge::BinaryRight)?;
                #[cfg(feature = "internal-checker")]
                if self.occurrence_typing.checker_directives_enabled()
                    && matches!(self.mode, WalkMode::Callable(_) | WalkMode::CallableAllocationLength(_))
                {
                    let checked = &self.structure.checked_types.expressions;
                    if let (Some(lhs),Some(rhs),Some(output)) = (checked.get(&left),checked.get(&right),checked.get(&ordinal)) {
                        if lhs == rhs && is_integer_type(lhs)
                            && ((*output == ScalarType::Bool && super::symbolic_integer::IntegerRelation::from_operator(operator).is_some())
                                || (output == lhs && matches!(operator, BinaryOperator::Add | BinaryOperator::Subtract
                                    | BinaryOperator::Multiply | BinaryOperator::Divide | BinaryOperator::Remainder)))
                        {
                            self.structure.prepared_range_binary.insert(ordinal, (left,operator.clone(),right));
                        } else if lhs == &ScalarType::F64 && lhs == rhs
                            && ((*output == ScalarType::Bool && super::symbolic_integer::IntegerRelation::from_operator(operator).is_some())
                                || (output == lhs && matches!(operator,BinaryOperator::Add | BinaryOperator::Subtract
                                    | BinaryOperator::Multiply | BinaryOperator::Divide)))
                        {
                            self.structure.observed_f64_binary.insert(ordinal,(left,operator.clone(),right));
                        } else if is_integer_type(lhs) && lhs==rhs && lhs==output
                            && matches!(operator,BinaryOperator::WrappingAdd|BinaryOperator::BitAnd|BinaryOperator::BitXor
                                |BinaryOperator::BitOr|BinaryOperator::ShiftLeft|BinaryOperator::ShiftRight) {
                            self.structure.prepared_machine_integer_binary.insert(ordinal,(left,operator.clone(),right));
                        } else if lhs==rhs && matches!(lhs,ScalarType::Enum(_)) && *output==ScalarType::Bool
                            && matches!(operator,BinaryOperator::Equal|BinaryOperator::NotEqual) {
                            self.structure.observed_enum_comparisons.insert(ordinal,(left,operator.clone(),right));
                        }
                    }
                    if self.structure.checked_types.expressions.get(&ordinal) == Some(&ScalarType::Bool)
                        && [left,right].iter().all(|value| self.structure.checked_types.expressions.get(value) == Some(&ScalarType::F32))
                        && super::symbolic_integer::IntegerRelation::from_operator(operator).is_some() {
                        self.structure.projected_f32_comparisons.insert(ordinal, (left, operator.clone(), right));
                    }
                    if self.structure.checked_types.expressions.get(&ordinal) == Some(&ScalarType::F32)
                        && [left,right].iter().all(|value| self.structure.checked_types.expressions.get(value) == Some(&ScalarType::F32))
                        && matches!(operator, BinaryOperator::Add | BinaryOperator::Subtract | BinaryOperator::Multiply | BinaryOperator::Divide) {
                        self.structure.projected_f32_math.insert(ordinal, (left, operator.clone(), right));
                    }
                    if let Some(comparison) = super::checker_flow::IntegerComparison::from_expression(expression) {
                        let ty = self.structure.checked_types.expressions.get(&left);
                        if matches!(&self.plain_names, PlainNameFacts::Prepared(names)
                            if matches!(names.get(&left), Some(PlainNameIdentity::ModuleValue(_))))
                            && ty.is_some_and(|ty| is_integer_type(ty)
                                && self.structure.checked_types.expressions.get(&right) == Some(ty)
                                && super::typecheck::integer_literal_fits_type(&comparison.bound, ty))
                            && self.structure.checked_types.expressions.get(&ordinal) == Some(&ScalarType::Bool) {
                            self.structure.checker_module_integer_comparisons.insert(ordinal,
                                (left, operator.clone(), comparison.bound.into_owned()));
                        }
                    }
                }
                if matches!(operator, BinaryOperator::And | BinaryOperator::Or) {
                    let evaluate_right_when = matches!(operator, BinaryOperator::And);
                    assert!(self
                        .short_circuits
                        .insert(
                            ordinal,
                            ShortCircuitRegion {
                                span: expression_span(expression),
                                left,
                                right,
                                evaluate_right_when,
                                bypass: !evaluate_right_when,
                                join: ordinal,
                            }
                        )
                        .is_none());
                }
            }
            ScalarExpression::Unary { operator, operand, .. } => {
                let child = self.expression_at(operand, names, types, parent, OccurrenceEdge::UnaryOperand)?;
                #[cfg(feature = "internal-checker")]
                if self.occurrence_typing.checker_directives_enabled() && matches!(self.mode, WalkMode::Callable(_))
                    && *operator == super::UnaryOperator::LogicalNot
                    && [ordinal, child].iter().all(|site| self.structure.checked_types.expressions.get(site) == Some(&ScalarType::Bool))
                {
                    self.structure.observed_bool_negations.insert(ordinal, child);
                }
                #[cfg(feature = "internal-checker")]
                if self.occurrence_typing.checker_directives_enabled() && matches!(self.mode, WalkMode::Callable(_))
                    && *operator == super::UnaryOperator::Negate
                    && self.structure.checked_types.expressions.get(&ordinal).is_some_and(|ty|
                        is_integer_type(ty) && self.structure.checked_types.expressions.get(&child)==Some(ty))
                {
                    self.structure.observed_integer_negations.insert(ordinal,child);
                }
                #[cfg(feature = "internal-checker")]
                if self.occurrence_typing.checker_directives_enabled() && matches!(self.mode, WalkMode::Callable(_))
                    && *operator == super::UnaryOperator::Negate
                    && [ordinal, child].iter().all(|site| self.structure.checked_types.expressions.get(site) == Some(&ScalarType::F32))
                {
                    self.structure.observed_f32_negations.insert(ordinal,child);
                }
                #[cfg(feature = "internal-checker")]
                if self.occurrence_typing.checker_directives_enabled() && matches!(self.mode,WalkMode::Callable(_))
                    && *operator == super::UnaryOperator::Negate
                    && [ordinal,child].iter().all(|site| self.structure.checked_types.expressions.get(site) == Some(&ScalarType::F64))
                {
                    self.structure.observed_f64_negations.insert(ordinal,child);
                }
                let _ = (operator, child);
            }
            ScalarExpression::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                let condition =
                    self.expression_at(condition, names, types, parent, OccurrenceEdge::Condition)?;
                let then_block = self.block(
                    then_branch,
                    names,
                    types,
                    parent,
                    OccurrenceEdge::ThenBranch,
                    initializer_statement,
                )?;
                let else_block = self.block(
                    else_branch,
                    names,
                    types,
                    parent,
                    OccurrenceEdge::ElseBranch,
                    initializer_statement,
                )?;
                assert!(self
                    .conditionals
                    .insert(
                        ordinal,
                        ConditionalRegion::Value {
                            span: expression_span(expression),
                            condition,
                            then_block,
                            else_block,
                            resume: ordinal,
                        }
                    )
                    .is_none());
            }
            ScalarExpression::UnitIf {
                condition,
                then_branch,
                ..
            } => {
                let condition =
                    self.expression_at(condition, names, types, parent, OccurrenceEdge::Condition)?;
                let then_block = self.block(
                    then_branch,
                    names,
                    types,
                    parent,
                    OccurrenceEdge::ThenBranch,
                    initializer_statement,
                )?;
                assert!(self
                    .conditionals
                    .insert(
                        ordinal,
                        ConditionalRegion::Unit {
                            span: expression_span(expression),
                            condition,
                            then_block,
                            fallthrough: ordinal,
                        }
                    )
                    .is_none());
            }
            ScalarExpression::Block(block) => {
                self.block(block, names, types, parent, OccurrenceEdge::BlockBody, false)?;
            }
            ScalarExpression::RawAddress { place, .. }
            | ScalarExpression::CheckedAddress { place, .. }
            | ScalarExpression::Dereference { place, .. }
            | ScalarExpression::IndexedRead { place, .. } => {
                let role = if matches!(expression, ScalarExpression::RawAddress { .. } | ScalarExpression::CheckedAddress { .. }) {
                    ModuleStorageRole::Address
                } else {
                    ModuleStorageRole::Project
                };
                self.place_at(place, names, types, parent, OccurrenceEdge::ExpressionPlace, role)?;
            }
            ScalarExpression::ValueField { receiver, .. } => {
                self.expression(receiver, names, types, parent, OccurrenceEdge::ValueFieldReceiver)?;
                if let Some(id) = self.occurrence_typing.take_value_field(expression) {
                    self.structure.value_fields.insert(ordinal, id);
                }
            }
            ScalarExpression::StructLiteral { fields, .. } => {
                #[cfg(feature = "internal-checker")]
                let mut all_fields_are_f32 = !fields.is_empty();
                for (position, field) in fields.iter().enumerate() {
                    let ordinal = self.expression_at(
                        &field.value,
                        names,
                        types,
                        parent,
                        OccurrenceEdge::AggregateField(position),
                    )?;
                    if let Some(id) = self.occurrence_typing.take_literal_field(&field.value) {
                        self.structure.literal_fields.insert(ordinal, id);
                    }
                    #[cfg(feature = "internal-checker")]
                    { all_fields_are_f32 &= self.structure.checked_types.expressions.get(&ordinal) == Some(&ScalarType::F32); }
                }
                #[cfg(feature = "internal-checker")]
                if matches!(self.mode, WalkMode::Callable(_)) && all_fields_are_f32 {
                    self.structure.projected_struct_literals.insert(ordinal, fields.len());
                }
            }
            ScalarExpression::ArrayLiteral { elements, .. } => {
                for (position, element) in elements.iter().enumerate() {
                    self.expression(
                        element,
                        names,
                        types,
                        parent,
                        OccurrenceEdge::AggregateElement(position),
                    )?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn place_at(
        &mut self,
        place: &ScalarPlace,
        names: &BTreeMap<String, WalkBinding>,
        types: &BTreeMap<String, ScalarType>,
        parent: OccurrenceParent,
        edge: OccurrenceEdge,
        storage_role: ModuleStorageRole,
    ) -> Result<OccurrenceOrdinal, ReferenceAnalysisError> {
        let ordinal = self.record_occurrence(
            OccurrenceRole::Place,
            scalar_place_target_span(place),
            parent,
            edge,
        );
        if let Some(ty) = self.occurrence_typing.take_place_type(place) {
            self.structure.checked_types.places.insert(ordinal, ty);
        }
        if let Some(access) = self.occurrence_typing.take_checked_access(place) {
            self.structure.checked_access.insert(ordinal, access);
        }
        if edge == OccurrenceEdge::PlaceBase {
            if let Some(source) = self.occurrence_typing.take_resolved_namespace_place(place) {
                self.structure
                    .resolved_namespace_places
                    .insert(ordinal, source);
            }
        }
        let parent = OccurrenceParent::Place(ordinal);
        match place {
            ScalarPlace::Contextual { .. } => {
                #[cfg(any(test, feature = "internal-checker"))]
                self.structure.checker_contextual_occurrences.insert(ordinal);
            }
            ScalarPlace::Name { name, .. } => {
                if !self.structure.resolved_namespace_places.contains_key(&ordinal) {
                    let context = match &self.mode {
                        WalkMode::ModuleInitialization { source, declarations } => Some((*source, *declarations, false)),
                        WalkMode::Callable(callable) => Some((callable.target_resolver.source,
                            callable.target_resolver.declarations, true)),
                        WalkMode::CallableAllocationLength(resolver) => Some((resolver.source, resolver.declarations, true)),
                        WalkMode::StructuralOnly => None,
                    };
                    if let Some((source, declarations, callable)) = context {
                        if names.get(name).is_none_or(|binding| callable && binding.introduced_by_assignment) {
                            Self::storage_use(&mut self.structure, declarations, source, name, ordinal, storage_role);
                        }
                    }
                }
                if let WalkMode::ModuleInitialization {
                    source,
                    declarations,
                } = &self.mode
                {
                    if !matches!(edge, OccurrenceEdge::AssignmentDestination { .. }) {
                        self.occurrences[ordinal.0].requires_named_place_root = true;
                        if !self
                            .structure
                            .resolved_namespace_places
                            .contains_key(&ordinal)
                        {
                            if let Some(identity) =
                                initializer_storage(name, names, source, declarations)
                            {
                                self.initialization_identities
                                    .roots
                                    .insert(ordinal, identity);
                            }
                        }
                    }
                }
                if let NamedPlaceRootFacts::Prepared(roots) = &mut self.named_place_roots {
                    if !matches!(edge, OccurrenceEdge::AssignmentDestination { .. }) {
                        self.occurrences[ordinal.0].requires_named_place_root = true;
                        if self
                            .structure
                            .resolved_namespace_places
                            .contains_key(&ordinal)
                        {
                            return Ok(ordinal);
                        }
                        let resolver = match &self.mode {
                            WalkMode::Callable(callable) => callable.target_resolver,
                            WalkMode::CallableAllocationLength(resolver) => *resolver,
                            _ => unreachable!("named place roots are owned by a prepared callable"),
                        };
                        let module = resolver.declarations.value_token(resolver.source, name);
                        let identity = match names.get(name) {
                            Some(binding)
                                if !binding.introduced_by_assignment || module.is_none() =>
                            {
                                Some(NamedPlaceRootIdentity::Lexical(
                                    binding.reference_id(resolver.source, resolver.function_span),
                                ))
                            }
                            _ => module.map(|span| {
                                NamedPlaceRootIdentity::ModuleValue(SourceSpan::new(
                                    resolver.source.clone(),
                                    span,
                                ))
                            }),
                        };
                        if let Some(identity) = identity {
                            roots.insert(ordinal, identity);
                        }
                    }
                }
            }
            ScalarPlace::Field { base, field, .. } => {
                #[cfg(feature = "internal-checker")]
                if matches!(self.structure.checked_types.places.get(&ordinal), Some(ScalarType::F32|ScalarType::F64|ScalarType::I32|ScalarType::U8)) {
                    if let ScalarFieldReference::Resolved(field) = field {
                        self.structure.projected_place_fields.insert(ordinal, field.clone());
                    }
                }
                #[cfg(feature = "internal-checker")]
                let qualified_receiver = match base.as_ref() {
                    ScalarPlace::Name { name, .. } if matches!(edge, OccurrenceEdge::AssignmentDestination { .. })
                        => Some(name.as_str()),
                    _ => None,
                };
                let base = self.place_at(base, names, types, parent, OccurrenceEdge::PlaceBase, storage_role)?;
                if let (Some(source), ScalarFieldReference::Unresolved { name, .. }) =
                    (self.structure.resolved_namespace_places.get(&base).cloned(), field)
                {
                    let declarations = match &self.mode {
                        WalkMode::ModuleInitialization { declarations, .. } => Some(*declarations),
                        WalkMode::Callable(callable) => Some(callable.target_resolver.declarations),
                        WalkMode::CallableAllocationLength(resolver) => Some(resolver.declarations),
                        WalkMode::StructuralOnly => None,
                    };
                    if let Some(declarations) = declarations {
                        Self::storage_use(&mut self.structure, declarations, &source, name, ordinal, storage_role);
                    }
                    #[cfg(feature = "internal-checker")]
                    if let (Some(receiver), WalkMode::ModuleInitialization { source:caller,declarations }) =
                        (qualified_receiver, &self.mode)
                    {
                        self.occurrences[ordinal.0].requires_initializer_qualified_destination = true;
                        if let (Some(qualifier),Some(declaration)) =
                            (declarations.value_token(caller,receiver),declarations.value_token(&source,name))
                        {
                            self.initialization_identities.qualified_destinations
                                .insert(ordinal,(qualifier,SourceSpan::new(source,declaration)));
                        }
                    }
                }
            }
            ScalarPlace::Index { base, index, .. } => {
                self.place_at(base, names, types, parent, OccurrenceEdge::PlaceBase, storage_role)?;
                self.expression(index, names, types, parent, OccurrenceEdge::PlaceIndex)?;
            }
            ScalarPlace::Dereference { pointer, .. } => self.expression(
                pointer,
                names,
                types,
                parent,
                OccurrenceEdge::DereferencePointer,
            )?,
        }
        Ok(ordinal)
    }

    fn block(
        &mut self,
        block: &ScalarBlock,
        outer: &BTreeMap<String, WalkBinding>,
        outer_types: &BTreeMap<String, ScalarType>,
        parent: OccurrenceParent,
        edge: OccurrenceEdge,
        initializer_statement: bool,
    ) -> Result<BlockOrdinal, ReferenceAnalysisError> {
        let ordinal = BlockOrdinal(self.structure.blocks.len());
        self.reserve_legacy_blocks
            .push(self.reserve_legacy(parent, edge));
        self.structure
            .blocks
            .push(BlockRegion::new(block.span, Vec::new(), block.unsafe_context));
        assert!(self
            .structure
            .edges
            .insert((parent, edge), OccurrenceNode::Block(ordinal))
            .is_none());
        self.block_items(block, outer, outer_types, ordinal, initializer_statement)?;
        Ok(ordinal)
    }

    fn block_items(
        &mut self,
        block: &ScalarBlock,
        outer: &BTreeMap<String, WalkBinding>,
        outer_types: &BTreeMap<String, ScalarType>,
        ordinal: BlockOrdinal,
        initializer_statement: bool,
    ) -> Result<(), ReferenceAnalysisError> {
        let mut items = Vec::new();
        let mut scope = WalkScope {
            names: outer.clone(),
            types: outer_types.clone(),
        };
        for (item_index, (item, role)) in block.items_with_output_roles().enumerate() {
            items.push(self.block_item(
                item,
                role,
                BlockPosition {
                    block: ordinal,
                    item: item_index,
                },
                block.span,
                &mut scope,
                initializer_statement,
            )?);
        }
        self.structure.blocks[ordinal.0].items = items;
        Ok(())
    }

    fn binding_allocation_lengths(
        &mut self,
        binding: &ScalarBinding,
        position: BlockPosition,
        scope: &WalkScope,
    ) -> Result<BindingInitialization, ReferenceAnalysisError> {
        let callable = if let WalkMode::Callable(callable) = &self.mode {
            let length_mode = if callable.prepared {
                WalkMode::CallableAllocationLength(callable.target_resolver)
            } else {
                WalkMode::StructuralOnly
            };
            Some(std::mem::replace(&mut self.mode, length_mode))
        } else {
            None
        };
        let names = BTreeMap::new();
        let types = BTreeMap::new();
        let (names, types) = match &self.mode {
            WalkMode::ModuleInitialization { .. } | WalkMode::CallableAllocationLength(_) => {
                (&scope.names, &scope.types)
            }
            _ => (&names, &types),
        };
        let lengths = binding
            .receivers
            .iter()
            .enumerate()
            .filter_map(|(receiver, slot)| Some((receiver, slot.allocation_length.as_ref()?)))
            .map(|(receiver, length)| {
                let expression = self.expression_at(
                    length,
                    names,
                    types,
                    OccurrenceParent::Block(position.block),
                    OccurrenceEdge::BindingAllocationLength {
                        item: position.item,
                        position: receiver,
                    },
                )?;
                #[cfg(feature = "internal-checker")]
                if self.occurrence_typing.checker_directives_enabled()
                    && matches!(self.mode, WalkMode::CallableAllocationLength(_))
                {
                    if let Some(origin) = self.checked_affine_lexical_origin(expression,length,&ScalarType::U64) {
                        self.structure.checker_runtime_array_affine_lengths.insert(expression,origin);
                    }
                }
                Ok(BindingAllocationLengthSlot {
                    position: receiver,
                    expression,
                    ty: ScalarType::U64,
                })
            })
            .collect::<Result<Vec<_>, _>>();
        if let Some(callable) = callable {
            self.mode = callable;
        }
        Ok(BindingInitialization::Allocation { lengths: lengths? })
    }

    fn binding_outputs(
        &mut self,
        binding: &ScalarBinding,
        position: BlockPosition,
        scope: &WalkScope,
    ) -> Result<BindingOutputs, ReferenceAnalysisError> {
        let parent = OccurrenceParent::Block(position.block);
        let item_index = position.item;
        let WalkScope { names, types } = scope;
        let mut evaluate = |value: &ScalarExpression, output| {
            let edge = if binding.is_allocation {
                OccurrenceEdge::QueryAllocationPlaceholder {
                    item: item_index,
                    output,
                }
            } else {
                OccurrenceEdge::BindingRoot {
                    item: item_index,
                    output,
                }
            };
            let ordinal = self.expression_at(value, names, types, parent, edge)?;
            if matches!(edge, OccurrenceEdge::QueryAllocationPlaceholder { .. })
                && matches!(value, ScalarExpression::Integer { value, span }
                    if *span == binding.span && value == &BigInt::from(0))
            {
                self.structure
                    .synthetic_expressions
                    .insert(ordinal, SyntheticOccurrence::QueryAllocationPlaceholder);
            }
            Ok::<_, ReferenceAnalysisError>(ordinal)
        };
        let ScalarBindingOutput::Evaluate(primary) = binding.output_source(0) else {
            unreachable!("primary binding output evaluates its source")
        };
        let primary = evaluate(primary, 0)?;
        let output_count = match binding.output_origin {
            ScalarBindingOutputOrigin::SingleExpression => binding.receivers.len(),
            ScalarBindingOutputOrigin::IndependentExpressions => binding.output_values.len(),
        };
        let mut secondary = Vec::with_capacity(output_count.saturating_sub(1));
        for position in 1..output_count {
            let output = match binding.output_source(position) {
                ScalarBindingOutput::Evaluate(value) => BindingOutput::Evaluate {
                    position,
                    expression: evaluate(value, position)?,
                },
                ScalarBindingOutput::ProjectPrimary { output } => {
                    BindingOutput::ProjectPrimary { output }
                }
            };
            secondary.push(output);
        }
        Ok(BindingOutputs { primary, secondary })
    }

    #[cfg(feature = "internal-checker")]
    fn checked_affine_lexical_origin(
        &self, mut site:OccurrenceOrdinal, mut expression:&ScalarExpression, ty:&ScalarType,
    ) -> Option<CheckerIntegerCallArgument> {
        use super::checker_flow::concrete_integer_literal;
        let PlainNameFacts::Prepared(names)=&self.plain_names else{return None;};
        let mut steps=Vec::new();
        while let ScalarExpression::Binary{operator,left,right,..}=expression {
            let parent=OccurrenceParent::Expression(site);
            let OccurrenceNode::Expression(l)=self.structure.edges.get(&(parent,OccurrenceEdge::BinaryLeft))? else{return None;};
            let OccurrenceNode::Expression(r)=self.structure.edges.get(&(parent,OccurrenceEdge::BinaryRight))? else{return None;};
            if [site,*l,*r].iter().any(|at|self.structure.checked_types.expressions.get(at)!=Some(ty)){return None;}
            let literal=|value:&ScalarExpression| {
                let n=concrete_integer_literal(value)?;
                super::typecheck::integer_literal_fits_type(&n,ty).then(||n.into_owned())
            };
            let (step,next,next_site)=match (operator,literal(left),literal(right)) {
                (BinaryOperator::Add,None,Some(k))=>((false,k),left.as_ref(),*l),
                (BinaryOperator::Add,Some(k),None)=>((false,k),right.as_ref(),*r),
                (BinaryOperator::Subtract,None,Some(k))=>((false,-k),left.as_ref(),*l),
                (BinaryOperator::Subtract,Some(k),None)=>((true,k),right.as_ref(),*r),
                _=>return None,
            };
            steps.push(step);
            expression=next;
            site=next_site;
        }
        if steps.is_empty() || !matches!(expression,ScalarExpression::Name{..})
            || !matches!(names.get(&site),Some(PlainNameIdentity::Lexical(_))) {return None;}
        steps.reverse();
        Some(CheckerIntegerCallArgument::AffineLexical {source:site,steps:steps.into_boxed_slice()})
    }

    #[cfg(any(test, feature = "internal-checker"))]
    fn checker_integer_call_arguments(
        &self,
        binding: &ScalarBinding,
        call: OccurrenceOrdinal,
    ) -> Option<CheckerIntegerCallArguments> {
        let ScalarExpression::Call { arguments, .. } = &binding.value else {
            return None;
        };
        let signature = self.checked_call_signatures.get(&call)?;
        let [output] = signature.outputs.outputs.as_slice() else {
            return None;
        };
        if (!is_integer_type(&output.ty) && !(cfg!(feature="internal-checker") && output.ty==ScalarType::Bool))
            || output.ty != binding.declared_type {
            return None;
        }
        self.checker_integer_call_argument_sites(arguments, call, signature, false)
    }

    #[cfg(any(test, feature = "internal-checker"))]
    fn checker_integer_call_argument_sites(
        &self, arguments: &[ScalarExpression], call: OccurrenceOrdinal,
        signature: &CheckedCallSignature, grouped_receipt: bool,
    ) -> Option<CheckerIntegerCallArguments> {
        #[cfg(not(feature = "internal-checker"))]
        let _ = grouped_receipt;
        let describe = |slot, expression: &ScalarExpression, parameter: &ScalarType| {
            let OccurrenceNode::Expression(argument) = self.structure.edges.get(&(
                OccurrenceParent::Expression(call),
                OccurrenceEdge::CallArgument(slot),
            ))? else {
                return None;
            };
            if self.structure.checked_types.expressions.get(argument)? != parameter { return None; }
            #[cfg(feature = "internal-checker")]
            if *parameter == ScalarType::Bool {
                return Some((*argument,CheckerIntegerCallArgument::ExactBoolean(match expression {
                    ScalarExpression::Name{..}=>None,
                    ScalarExpression::Boolean{value,..}=>Some(*value),
                    _=>return None,
                })));
            }
            if !is_integer_type(parameter) { return None; }
            let origin = match expression {
                ScalarExpression::Integer { value, .. } => CheckerIntegerCallArgument::Literal(value.clone()),
                #[cfg(feature = "internal-checker")]
                ScalarExpression::Unary { operator: super::UnaryOperator::Negate, .. }
                    if matches!(signature.outputs.outputs.as_slice(),[output] if output.ty==ScalarType::Bool) =>
                    CheckerIntegerCallArgument::Literal(self.structure.checker_ordinary_call_integer_literals.get(argument)
                        .filter(|value|super::typecheck::integer_literal_fits_type(value,parameter))?.clone()),
                ScalarExpression::Name { .. } => CheckerIntegerCallArgument::PlainName,
                ScalarExpression::Contextual { .. } if arguments.len() == 1 =>
                    CheckerIntegerCallArgument::ContextualValue,
                #[cfg(feature = "internal-checker")]
                ScalarExpression::Binary { operator: super::BinaryOperator::Subtract, .. }
                    if arguments.len() == 1 && self.structure.checker_integer_call_subtractions.contains_key(argument) =>
                    CheckerIntegerCallArgument::RankedSelfDescent,
                #[cfg(feature = "internal-checker")]
                ScalarExpression::Binary { .. } => self.checked_affine_lexical_origin(*argument,expression,parameter)?,
                _ => return None,
            };
            Some((*argument, origin))
        };
        match (arguments, signature.parameters.as_slice()) {
            #[cfg(feature = "internal-checker")]
            ([], []) if self.structure.checker_direct_targets.contains_key(&call) => Some(CheckerIntegerCallArguments::Nullary),
            ([argument], [parameter]) => Some(CheckerIntegerCallArguments::Single(describe(0, argument, parameter)?)),
            ([first, second], [first_ty, second_ty]) => Some(CheckerIntegerCallArguments::Pair(Box::new([
                describe(0, first, first_ty)?, describe(1, second, second_ty)?,
            ]))),
            #[cfg(feature = "internal-checker")]
            (expressions, parameters) if expressions.len() == parameters.len()
                && parameters.len() >= 3
                && parameters.iter().all(|ty|is_integer_type(ty)||*ty==ScalarType::Bool) =>
            {
                let WalkMode::Callable(walk) = &self.mode else { return None; };
                let source = walk.target_resolver.source;
                let association = walk.call_occurrences.binary_search_by_key(&call.0, |site| site.ordinal.0).ok()?;
                let site = walk.sites.get(walk.call_occurrences[association].site)?;
                let ResolvedCallTarget::ModuleCallable { source: owner, declaration_span, concrete: ConcreteCallSelection::Declaration } =
                    &site.target else { return None; };
                let proof_targets=&walk.target_resolver.declarations.checker_proof_targets;
                if !self.structure.checker_direct_targets.contains_key(&call)
                    || !(grouped_receipt || proof_targets.contains(&(owner, *declaration_span))
                        || proof_targets.contains(&(source, walk.checker_name_span)))
                {
                    return None;
                }
                // A grouped return uses a separate authenticated, ordered
                // consumer capable of replaying the typed joint receipt.
                // Merely recording these arguments confers no proof authority.
                let sites = expressions.iter().zip(parameters).enumerate().map(|(i, (argument, ty))| {
                    let site = describe(i, argument, ty)?;
                    match &site.1 {
                        CheckerIntegerCallArgument::Literal(value) if super::typecheck::integer_literal_fits_type(value, ty) => Some(site),
                        CheckerIntegerCallArgument::PlainName | CheckerIntegerCallArgument::AffineLexical {..}
                        | CheckerIntegerCallArgument::ExactBoolean(_) => Some(site),
                        _ => None,
                    }
                }).collect::<Option<Box<[_]>>>()?;
                if owner.project != source.project || owner.package != source.package {
                    // Preserve the original lexical identity of each argument here. The
                    // caller verifies independence, coincidence, and the actual joint
                    // return relation; enrollment alone does not prove any of them.
                    let PlainNameFacts::Prepared(identities) = &self.plain_names else { return None; };
                    if sites.iter().any(|(ordinal,arg)| matches!(arg,CheckerIntegerCallArgument::PlainName)
                        && !matches!(identities.get(ordinal),Some(PlainNameIdentity::Lexical(_)))) {return None;}
                }
                Some(CheckerIntegerCallArguments::Wide(sites))
            }
            _ => None,
        }
    }

    #[cfg(any(test, feature = "internal-checker"))]
    fn record_contextual_signed_literal(
        &mut self,
        ordinal: OccurrenceOrdinal,
        value: &ScalarExpression,
        ty: &ScalarType,
    ) {
        if !matches!(value, ScalarExpression::Unary {
            operator: super::UnaryOperator::Negate, ..
        }) || self.structure.checked_types.expressions.get(&ordinal) != Some(ty) {
            return;
        }
        if let Some(literal) = super::checker_flow::concrete_integer_literal(value)
            .filter(|literal| super::typecheck::integer_literal_fits_type(literal, ty))
        {
            self.structure.checker_integer_literals.insert(ordinal, literal.into_owned());
        }
    }

    #[cfg(feature = "internal-checker")]
    fn contextual_counter_update(
        &self, rhs: OccurrenceOrdinal, value: &ScalarExpression,
        destination: &ReferenceBindingId, ty: &ScalarType,
    ) -> Option<CheckerContextualCounterUpdate> {
        let ScalarExpression::Binary { left, .. } = value else { return None; };
        let ScalarExpression::Contextual { binding, .. } = left.as_ref() else { return None; };
        if binding != destination || self.structure.checked_types.expressions.get(&rhs)? != ty { return None; }
        let (operator, [(_, None), (operand, literal)]) =
            self.simple_integer_operation_with_context(rhs, value, false, true)? else { return None; };
        let amount = if let Some(literal) = literal {
            CheckerContextualCounterOperand::Literal(literal.into_owned())
        } else {
            let ScalarExpression::Binary { right, .. } = value else { return None; };
            if !matches!(operator, BinaryOperator::Add | BinaryOperator::Subtract)
                || !matches!(right.as_ref(), ScalarExpression::Name { .. })
                || self.structure.checked_types.expressions.get(&operand)? != ty { return None; }
            let PlainNameFacts::Prepared(names) = &self.plain_names else { return None; };
            let PlainNameIdentity::Lexical(binding) = names.get(&operand)? else { return None; };
            CheckerContextualCounterOperand::Lexical(binding.clone())
        };
        Some(CheckerContextualCounterUpdate { rhs, operator, amount })
    }

    fn binding_region(
        &mut self,
        binding: &ScalarBinding,
        position: BlockPosition,
        block_span: ByteSpan,
        scope: &mut WalkScope,
    ) -> Result<BindingRegion, ReferenceAnalysisError> {
        let initialization = if binding.is_allocation {
            if matches!(&self.mode, WalkMode::Callable(_)) {
                let outputs = self.binding_outputs(binding, position, scope)?;
                let WalkMode::Callable(callable) = &mut self.mode else {
                    unreachable!("callable binding output traversal")
                };
                assert!(callable
                    .query_allocation_outputs
                    .insert((position.block, position.item), outputs)
                    .is_none());
            }
            self.binding_allocation_lengths(binding, position, scope)?
        } else {
            BindingInitialization::Outputs(self.binding_outputs(binding, position, scope)?)
        };
        #[cfg(any(test, feature = "internal-checker"))]
        if self.occurrence_typing.checker_directives_enabled()
            && matches!(self.mode, WalkMode::Callable(_))
        {
            if let (BindingInitialization::Outputs(outputs), [receiver]) = (&initialization, binding.receivers.as_slice()) {
                if receiver.contextual_storage.is_some() && outputs.secondary.is_empty() {
                    if let ScalarBindingOutput::Evaluate(value) = binding.output_source(0) {
                        self.record_contextual_signed_literal(outputs.primary, value, &receiver.ty);
                        #[cfg(feature = "internal-checker")]
                        if receiver.ty == ScalarType::Bool
                            && self.structure.checked_types.expressions.get(&outputs.primary) == Some(&ScalarType::Bool)
                        {
                            if let ScalarExpression::Boolean { value, .. } = value {
                                self.structure.checker_ordinary_literal_atoms.insert(outputs.primary,
                                    BigInt::from(u8::from(*value)));
                            }
                        }
                    }
                }
            }
        }
        #[cfg(any(test, feature = "internal-checker"))]
        let mut checker_local = match (&initialization, &self.mode) {
            (BindingInitialization::Outputs(outputs), WalkMode::Callable(callable))
                if self.occurrence_typing.checker_directives_enabled()
                    && binding.receivers.len() == 1
                    && outputs.secondary.is_empty() =>
            {
                if self.structure.checker_integer_literals.contains_key(&outputs.primary) {
                    Some((callable.target_resolver, None, false))
                } else if binding.receivers[0].contextual_storage.is_none()
                    && is_integer_type(&binding.declared_type)
                    && self.structure.checker_contextual_occurrences.contains(&outputs.primary)
                    && self.structure.checked_types.expressions.get(&outputs.primary) == Some(&binding.declared_type)
                {
                    Some((callable.target_resolver, None, true))
                } else {
                    self.checker_integer_call_arguments(binding, outputs.primary)
                        .map(|arguments| {
                            (callable.target_resolver, Some((outputs.primary, arguments)), false)
                        })
                }
            }
            _ => None,
        };
        #[cfg(feature = "internal-checker")]
        if let (BindingInitialization::Outputs(outputs), WalkMode::Callable(callable),
                ScalarExpression::Call { arguments, .. }) = (&initialization, &self.mode, &binding.value)
        {
            if self.occurrence_typing.checker_directives_enabled() && !binding.receivers.is_empty()
                && outputs.secondary.len() + 1 == binding.receivers.len()
                && outputs.secondary.iter().enumerate().all(|(slot, origin)|
                    matches!(origin, BindingOutput::ProjectPrimary { output } if *output == slot + 1))
                && binding.receivers.iter().all(|r| r.contextual_storage.is_none()
                    && (is_integer_type(&r.ty) || r.ty == ScalarType::Bool))
            {
                if let Some(signature) = self.checked_call_signatures.get(&outputs.primary)
                    .filter(|signature| self.structure.checker_direct_targets.contains_key(&outputs.primary)
                        && signature.outputs.outputs.len() > 1
                        && signature.outputs.outputs.len() >= binding.receivers.len()
                        && signature.outputs.outputs.iter().take(binding.receivers.len()).map(|slot| &slot.ty)
                            .eq(binding.receivers.iter().map(|r| &r.ty)))
                {
                    if let Some(arguments) = self.checker_integer_call_argument_sites(arguments, outputs.primary, signature, true) {
                        let resolver = callable.target_resolver;
                        let bindings = binding.receivers.iter().map(|receiver| {
                            let lexical = WalkBinding { declaration_span: receiver.name_span, block_span,
                                introduced_by_assignment: false };
                            (lexical.reference_id(resolver.source, resolver.function_span), receiver.ty.clone())
                        }).collect();
                        self.structure.checker_integer_call_groups.insert((position.block, position.item),
                            CheckerIntegerCallGroup { assignment: false, call: outputs.primary, bindings, arguments });
                    }
                }
            }
        }
        #[cfg(feature = "internal-checker")]
        if let (BindingInitialization::Outputs(outputs), [receiver])=(&initialization,binding.receivers.as_slice()) {
            if self.occurrence_typing.checker_directives_enabled() && matches!(self.mode, WalkMode::Callable(_))
                && outputs.secondary.is_empty() && receiver.contextual_storage.is_none() && is_integer_type(&receiver.ty)
                && self.structure.checked_types.expressions.get(&outputs.primary)==Some(&receiver.ty)
                && matches!(binding.output_source(0), ScalarBindingOutput::Evaluate(ScalarExpression::IndexedRead { .. }))
            {
                let place=self.structure.edges.get(&(OccurrenceParent::Expression(outputs.primary),OccurrenceEdge::ExpressionPlace)).copied();
                if let Some(OccurrenceNode::Place(site))=place {
                    if let Some(cell)=self.local_integer_array_cell(site) {
                        self.structure.checker_local_integer_array_reads.insert((position.block,position.item),cell);
                    }
                }
            }
        }
        #[cfg(feature = "internal-checker")]
        let mut ordinary_local = match (&initialization, &self.mode, &self.plain_names, binding.receivers.as_slice()) {
            (BindingInitialization::Outputs(outputs), WalkMode::Callable(callable), PlainNameFacts::Prepared(names), [receiver])
                if self.occurrence_typing.checker_directives_enabled() && outputs.secondary.is_empty()
                    && receiver.contextual_storage.is_none() && (is_integer_type(&receiver.ty) || receiver.ty == ScalarType::Bool)
                    && self.structure.checked_types.expressions.get(&outputs.primary) == Some(&receiver.ty) =>
            {
                let ScalarBindingOutput::Evaluate(expression) = binding.output_source(0) else { unreachable!() };
                let resolver = callable.target_resolver;
                self.ordinary_integer_local(outputs.primary, expression, &receiver.ty, names)
                    .or_else(|| {
                        let ScalarExpression::RuntimeMatch(site) = expression else { return None; };
                        let plan = &site.0;
                        if plan.source != *resolver.source || plan.owner != resolver.function_span
                            || position.block != self.structure.root || position.item != plan.prefix.len()
                            || site.ty() != &receiver.ty
                        { return None; }
                        let transfer = plan.check_transfer.as_ref()?.bind(&receiver.ty, |span, ty| {
                            let (name, declared) = plan.checked_input(span)?;
                            if declared != ty || scope.types.get(name)? != ty { return None; }
                            let PlainNameIdentity::Lexical(identity) = resolver.plain_name(name, &scope.names)? else { return None; };
                            (identity.declaration_span == span).then_some(identity)
                        })?;
                        let qualified_prefix = !plan.prefix.is_empty();
                        if qualified_prefix && !plan.prefix.iter().enumerate().all(|(item, declaration)| {
                            self.structure.checker_integer_call_locals.get(&(position.block, item)).is_some_and(|origin| {
                                origin.binding.declaration_span == declaration.declaration
                                    && self.structure.checker_direct_targets.contains_key(&origin.call)
                            })
                        }) {
                            return None;
                        }
                        Some(CheckerOrdinaryScalarLocalKind::EnumMatch { transfer, qualified_prefix })
                    })
                    .or_else(|| {
                        let MemberFacts::Prepared(members) = &self.members else { return None; };
                        let PreparedMemberIdentity::Lexical { binding, field } = members.get(&outputs.primary)?
                            else { return None; };
                        let key = *self.structure.checker_snapshot_bindings.get(&(binding.declaration_span, binding.block_span))?;
                        let (shape, leaf) = self.structure.select_nominal_snapshot_leaf(key, field.index, &receiver.ty)?;
                        Some(CheckerOrdinaryScalarLocalKind::SnapshotRead { shape, index: CheckerSnapshotReadIndex::Leaf(leaf) })
                    })
                    .or_else(|| self.ordinary_array_read(outputs.primary, expression, &receiver.ty))
                    .map(|kind| (outputs.primary, resolver, kind))
            }
            _ => None,
        };
        #[cfg(feature = "internal-checker")]
        if let (BindingInitialization::Outputs(outputs), WalkMode::Callable(callable), [receiver]) =
            (&initialization, &self.mode, binding.receivers.as_slice())
        {
            if self.occurrence_typing.checker_directives_enabled() && outputs.secondary.is_empty()
                && receiver.contextual_storage.is_none()
            {
                if self.occurrence_typing.checker_demands_snapshot(&binding.declared_type)
                    || (callable.checker_fixed_array_output
                        && matches!(binding.declared_type, ScalarType::Array { ref element, .. } if is_integer_type(element)))
                {
                    let key = (position.block, position.item);
                    let declarations = callable.target_resolver.declarations;
                    let source = if let ScalarBindingOutput::Evaluate(ScalarExpression::Name { name, .. }) =
                        binding.output_source(0)
                    {
                        self.checker_snapshot_copy(name, scope, outputs.primary, &receiver.ty, declarations)
                    } else {
                        None
                    };
                    let found = if let Some(copy) = source {
                        self.structure.checker_snapshot_copies.insert(key, copy);
                        true
                    } else {
                        let lexical = WalkBinding { declaration_span: receiver.name_span, block_span, introduced_by_assignment: false };
                        let identity = lexical.reference_id(callable.target_resolver.source, callable.target_resolver.function_span);
                        let ScalarBindingOutput::Evaluate(expression) = binding.output_source(0) else { unreachable!() };
                        if let Some(shape) = self.checker_snapshot_shape(
                            expression, outputs.primary, (&binding.declared_type, &identity), declarations,
                        ) {
                            self.structure.checker_snapshot_locals.insert(key, std::rc::Rc::new(shape));
                            true
                        } else {
                            false
                        }
                    };
                    if found {
                        self.structure.checker_snapshot_bindings.insert((receiver.name_span, block_span), key);
                    }
                }
            }
        }
        if matches!(
            self.mode,
            WalkMode::Callable(_)
                | WalkMode::CallableAllocationLength(_)
                | WalkMode::ModuleInitialization { .. }
        ) {
            for receiver in &binding.receivers {
                if let Some(id) = &receiver.contextual_storage {
                    #[cfg(any(test, feature = "internal-checker"))]
                    if self.occurrence_typing.checker_directives_enabled() {
                        self.structure.checker_integer_locals.insert((position.block, position.item), id.clone());
                        #[cfg(feature = "internal-checker")]
                        { self.structure.checker_has_bool_contextual_declaration |= receiver.ty == ScalarType::Bool; }
                        #[cfg(feature = "internal-checker")]
                        if is_integer_type(&receiver.ty) && matches!(&initialization,
                            BindingInitialization::Outputs(outputs) if outputs.secondary.is_empty()
                                && self.structure.checked_types.expressions.get(&outputs.primary) == Some(&receiver.ty))
                        {
                            self.structure.checker_contextual_declarations.insert((position.block, position.item));
                        }
                    }
                    #[cfg(not(any(test, feature = "internal-checker")))]
                    let _ = id;
                    continue;
                }
                scope
                    .types
                    .insert(receiver.name.clone(), receiver.ty.clone());
                let lexical = WalkBinding {
                    declaration_span: receiver.name_span,
                    block_span,
                    introduced_by_assignment: false,
                };
                #[cfg(feature = "internal-checker")]
                if self.occurrence_typing.checker_directives_enabled() && binding.receivers.len() == 1 {
                    if let WalkMode::Callable(callable)=&self.mode {
                        // Allocation spelling with an extent expression lowers to a
                        // runtime-sized array even when that expression is constant.
                        let shape=match (&receiver.ty,&initialization) {
                            (ScalarType::RuntimeArray {element,..},BindingInitialization::Allocation {lengths}) =>
                                match lengths.as_slice() {
                                    [slot] if slot.position==0 && slot.ty==ScalarType::U64
                                        && self.structure.checked_types.expressions.get(&slot.expression)==Some(&ScalarType::U64) =>
                                        Some((element.as_ref(),self.structure.prepared_range_literals.get(&slot.expression)
                                            .and_then(|value|u64::try_from(value).ok()),None)),
                                    _=>None,
                                },
                            (ScalarType::Array {element,length,..},BindingInitialization::Allocation { lengths })
                                if lengths.is_empty()=>Some((element.as_ref(),Some(*length),None)),
                            (ScalarType::Array {element,length,..},BindingInitialization::Outputs(outputs))
                                if outputs.secondary.is_empty() && matches!(&binding.value,ScalarExpression::ArrayLiteral { .. }) =>
                                    Some((element.as_ref(),Some(*length),Some(outputs.primary))),
                            _=>None,
                        };
                        if let Some((element,extent,initializer))=shape.filter(|(element,_,_)|is_integer_type(element)) {
                            let resolver=callable.target_resolver;
                            let owner=lexical.reference_id(resolver.source,resolver.function_span);
                            self.structure.checker_local_integer_array_roots.insert((position.block,position.item),owner.clone());
                            self.structure.checker_local_integer_arrays.insert(owner,CheckerLocalIntegerArray {
                                element:element.clone(),extent,initializer,cells:BTreeMap::new(),
                                observed_cells:BTreeMap::new(),uses_sparse_cells:false,
                            });
                        }
                    }
                }
                #[cfg(feature = "internal-checker")]
                if let (WalkMode::Callable(callable), BindingInitialization::Allocation { lengths })
                    = (&self.mode, &initialization)
                {
                    if self.occurrence_typing.checker_directives_enabled()
                        && matches!(receiver.ty, ScalarType::RuntimeArray { .. })
                        && binding.receivers.len() == 1
                    {
                        if let [length] = lengths.as_slice() {
                            if length.position == 0 && length.ty == ScalarType::U64 {
                                let resolver = callable.target_resolver;
                                let id = lexical.reference_id(resolver.source, resolver.function_span);
                                self.structure.checker_runtime_array_captures.insert(id.clone(),ReferenceBindingId {
                                    kind: ReferenceBindingKind::CheckerSnapshotField(0), ..id.clone()
                                });
                                self.structure.checker_runtime_array_lengths
                                    .insert((position.block, position.item), (id, length.expression));
                            }
                        }
                    }
                }
                #[cfg(any(test, feature = "internal-checker"))]
                if let Some((callable, from_call, contextual_read)) = checker_local.take() {
                    let binding = lexical.reference_id(callable.source, callable.function_span);
                    let key = (position.block, position.item);
                    if let Some((call, arguments)) = from_call {
                        #[cfg(feature = "internal-checker")]
                        self.record_named_nested_scalar_route(call, false);
                        self.structure.checker_integer_call_locals.insert(
                            key,
                            CheckerIntegerCallOrigin {
                                binding,
                                call,
                                arguments,
                            },
                        );
                    } else if contextual_read {
                        self.structure.checker_contextual_read_locals.insert(key, binding);
                    } else {
                        self.structure.checker_integer_locals.insert(key, binding);
                    }
                }
                #[cfg(feature = "internal-checker")]
                if let (WalkMode::Callable(callable), BindingInitialization::Outputs(outputs)) = (&self.mode, &initialization) {
                    if binding.receivers.len() == 1 && is_integer_type(&receiver.ty) && outputs.secondary.is_empty()
                        && receiver.contextual_storage.is_none()
                        && self.structure.checked_types.expressions.get(&outputs.primary) == Some(&receiver.ty)
                    {
                        let resolver = callable.target_resolver;
                        self.structure.projected_integer_locals.insert((position.block,position.item),
                            lexical.reference_id(resolver.source,resolver.function_span));
                        self.structure.checker_has_exact_nested_integer_local |=
                            self.structure.prepared_exact_integer_binary(outputs.primary)
                                .is_some_and(|(left,_,right)| [left,right].iter()
                                    .any(|operand| self.structure.prepared_exact_integer_binary(**operand).is_some()));
                    }
                    if binding.receivers.len() == 1 && matches!(receiver.ty,ScalarType::F32|ScalarType::F64)
                        && outputs.secondary.is_empty() && receiver.contextual_storage.is_none()
                        && self.structure.checked_types.expressions.get(&outputs.primary) == Some(&receiver.ty) {
                        let resolver = callable.target_resolver;
                        let binding=lexical.reference_id(resolver.source,resolver.function_span);
                        let target=if receiver.ty==ScalarType::F32 {&mut self.structure.projected_f32_locals}
                            else {&mut self.structure.observed_f64_locals};
                        target.insert((position.block,position.item),binding);
                    }
                    if binding.receivers.len() == 1 && receiver.ty == ScalarType::Bool && outputs.secondary.is_empty()
                        && self.structure.checker_module_integer_comparisons.contains_key(&outputs.primary) {
                        let resolver = callable.target_resolver;
                        self.structure.checker_module_integer_comparison_locals.insert((position.block, position.item),
                            lexical.reference_id(resolver.source, resolver.function_span));
                    }
                }
                #[cfg(feature = "internal-checker")]
                if let Some((source, callable, kind)) = ordinary_local.take() {
                    let binding = lexical.reference_id(callable.source, callable.function_span);
                    if let CheckerOrdinaryScalarLocalKind::BoolCall(call) = &kind {
                        self.record_named_nested_scalar_route(*call, false);
                    }
                    self.structure.checker_has_affine_scalar_local |= matches!(&kind,
                        CheckerOrdinaryScalarLocalKind::Arithmetic {
                            operator: BinaryOperator::Add | BinaryOperator::Subtract,
                            operands: [CheckerOrdinaryIntegerOperand::Literal(_), CheckerOrdinaryIntegerOperand::Lexical(_)]
                                | [CheckerOrdinaryIntegerOperand::Lexical(_), CheckerOrdinaryIntegerOperand::Literal(_)],
                        });
                    let finite = matches!(&kind, CheckerOrdinaryScalarLocalKind::Arithmetic {
                        operator: BinaryOperator::Multiply | BinaryOperator::Divide | BinaryOperator::Remainder, ..
                    });
                    self.structure.checker_has_finite_scalar_local |= finite;
                    self.structure.checker_has_authored_match_history |= matches!(kind,
                        CheckerOrdinaryScalarLocalKind::EnumMatch { qualified_prefix: false, .. });
                    self.structure.checker_has_extended_scalar_local |= finite || matches!(kind,
                        CheckerOrdinaryScalarLocalKind::Conditional | CheckerOrdinaryScalarLocalKind::SnapshotRead { .. }
                            | CheckerOrdinaryScalarLocalKind::EnumMatch { .. });
                    self.structure.checker_ordinary_scalar_locals.insert((position.block, position.item),
                        CheckerOrdinaryScalarLocal { binding, source, kind });
                }
                scope.names.insert(receiver.name.clone(), lexical);
            }
        }
        Ok(BindingRegion::new(initialization, binding))
    }

    #[cfg(feature = "internal-checker")]
    fn local_integer_array_cell(&mut self, site: OccurrenceOrdinal) -> Option<CheckerLocalIntegerCellUse> {
        let OccurrenceNode::Place(base) = *self.structure.edges.get(&(
            OccurrenceParent::Place(site), OccurrenceEdge::PlaceBase,
        ))? else { return None; };
        let OccurrenceNode::Expression(at) = *self.structure.edges.get(&(
            OccurrenceParent::Place(site), OccurrenceEdge::PlaceIndex,
        ))? else { return None; };
        let NamedPlaceRootFacts::Prepared(owners) = &self.named_place_roots else { return None; };
        let NamedPlaceRootIdentity::Lexical(owner) = owners.get(&base)? else { return None; };
        let roster = self.structure.checker_local_integer_arrays.get_mut(owner)?;
        let element=match self.structure.checked_types.places.get(&base)? {
            ScalarType::Array { element, length, .. } if Some(*length)==roster.extent=>element,
            ScalarType::RuntimeArray { element, .. } if roster.initializer.is_none()=>element,
            _=>return None,
        };
        if element.as_ref() != &roster.element || self.structure.checked_types.places.get(&site)? != &roster.element
            || self.structure.checked_types.expressions.get(&at)? != &ScalarType::U64
        { return None; }
        let coordinate=|index|ReferenceBindingId {
            kind: ReferenceBindingKind::CheckerSnapshotField(index), ..owner.clone()
        };
        let index=if let Some(literal)=self.structure.checker_integer_literals.get(&at) {
            let index=usize::try_from(literal).ok()?;
            let offset=u64::try_from(index).ok()?;
            if roster.extent.is_some_and(|extent|offset>=extent) {return None;}
            roster.cells.entry(index).or_insert_with(||coordinate(index));
            CheckerLocalIntegerIndex::Constant(index)
        } else {
            let PlainNameFacts::Prepared(names)=&self.plain_names else { return None; };
            let PlainNameIdentity::Lexical(binding)=names.get(&at)? else { return None; };
            // Fixed constructors enumerate authored elements only. Allocations
            // instead retain the typed identities of actual cell observations.
            if let Some(initializer)=roster.initializer {
                let extent=usize::try_from(roster.extent?).ok()?;
                if roster.cells.len()!=extent {
                    for index in 0..extent {
                        if !self.structure.edges.contains_key(&(OccurrenceParent::Expression(initializer),
                            OccurrenceEdge::AggregateElement(index))) {return None;}
                        roster.cells.entry(index).or_insert_with(||coordinate(index));
                    }
                }
            } else {
                roster.uses_sparse_cells=true;
            }
            CheckerLocalIntegerIndex::RetainedLexical(binding.clone())
        };
        if roster.initializer.is_none() {
            roster.observed_cells.entry(site.0).or_insert_with(|| [true,false].map(|coordinate| ReferenceBindingId {
                kind: ReferenceBindingKind::CheckerArrayObservation {occurrence:site.0,coordinate}, ..owner.clone()
            }));
        }
        Some(CheckerLocalIntegerCellUse { owner: owner.clone(), index, use_site: site })
    }

    #[cfg(feature = "internal-checker")]
    fn ordinary_array_read(
        &mut self, expression: OccurrenceOrdinal, ast: &ScalarExpression, ty: &ScalarType,
    ) -> Option<CheckerOrdinaryScalarLocalKind> {
        use super::checker_directive::{array_index_chain, CheckerSnapshotNode};
        let (_, indices) = array_index_chain(ast)?;
        let OccurrenceNode::Place(mut place) = *self.structure.edges.get(&(
            OccurrenceParent::Expression(expression), OccurrenceEdge::ExpressionPlace,
        ))? else { return None; };
        let mut steps = Vec::with_capacity(indices.len());
        let mut dynamic = false;
        for ast_index in indices {
            let OccurrenceNode::Place(base) = *self.structure.edges.get(&(
                OccurrenceParent::Place(place), OccurrenceEdge::PlaceBase,
            ))? else { return None; };
            let ScalarType::Array { length, .. } = self.structure.checked_types.places.get(&base)? else { return None; };
            let length = usize::try_from(*length).ok()?;
            if length == 0 { return None; }
            let offset = match ast_index {
                ScalarExpression::Integer { value, .. } => {
                    let index = usize::try_from(value).ok()?;
                    if index >= length { return None; }
                    CheckerSnapshotArrayOffset::Literal(index)
                }
                ScalarExpression::Name { .. } => {
                    let OccurrenceNode::Expression(index) = *self.structure.edges.get(&(
                        OccurrenceParent::Place(place), OccurrenceEdge::PlaceIndex,
                    ))? else { return None; };
                    let PlainNameFacts::Prepared(names) = &self.plain_names else { return None; };
                    if !matches!(names.get(&index), Some(PlainNameIdentity::Lexical(_)))
                        || self.structure.checked_types.expressions.get(&index) != Some(&ScalarType::U64)
                    {
                        return None;
                    }
                    dynamic = true;
                    CheckerSnapshotArrayOffset::Lexical(index)
                }
                _ => return None,
            };
            steps.push(CheckerSnapshotArrayStep { length, offset });
            place = base;
        }
        steps.reverse();
        let NamedPlaceRootFacts::Prepared(roots) = &self.named_place_roots else { return None; };
        let NamedPlaceRootIdentity::Lexical(binding) = roots.get(&place)? else { return None; };
        let key = *self.structure.checker_snapshot_bindings.get(&(binding.declaration_span, binding.block_span))?;
        let (shape, index) = if dynamic {
            let (shape, ()) = self.structure.select_snapshot(key, |shape| {
                let CheckerSnapshotNode::Array(elements) = &shape.root else { return None; };
                (elements.len() == steps.first()?.length).then_some(())
            })?;
            (shape, CheckerSnapshotReadIndex::ArrayPath(steps.into_boxed_slice()))
        } else {
            let (shape, leaf) = self.structure.select_snapshot_leaf(key, ty, |mut node| {
                for step in &steps {
                    let CheckerSnapshotNode::Array(elements) = node else { return None; };
                    let CheckerSnapshotArrayOffset::Literal(index) = step.offset else { return None; };
                    if elements.len() != step.length { return None; }
                    node = elements.get(index)?;
                }
                Some(node)
            })?;
            (shape, CheckerSnapshotReadIndex::Leaf(leaf))
        };
        Some(CheckerOrdinaryScalarLocalKind::SnapshotRead { shape, index })
    }

    #[cfg(feature = "internal-checker")]
    fn checker_snapshot_copy(
        &self, name: &str, scope: &WalkScope, occurrence: OccurrenceOrdinal, ty: &ScalarType,
        declarations: &CallDeclarationIndex<'_>,
    ) -> Option<CheckerSnapshotCopy> {
        let source = scope.names.get(name).filter(|binding| !binding.introduced_by_assignment)?;
        let source = *self.structure.checker_snapshot_bindings.get(&(source.declaration_span, source.block_span))?;
        let constructor = self.structure.checker_snapshot_copies.get(&source).map_or(source, |copy| copy.constructor);
        // Array type nodes include the declaration's spelling spans.
        // Compare checked lengths and leaf identity instead. Walk the two
        // types together, bounded by the original snapshot shape depth.
        let mut expected = ty;
        let mut actual = self.structure.checked_types.expressions.get(&occurrence)?;
        for _ in 0..=8 {
            match (expected, actual) {
                (ScalarType::Array { element: left, length: left_length, .. },
                 ScalarType::Array { element: right, length: right_length, .. }) if left_length == right_length =>
                {
                    expected = left;
                    actual = right;
                }
                (ScalarType::Struct(left), ScalarType::Struct(right)) if left == right
                    && declarations.structs.get(left)?.copy_policy == CopyPolicy::Copy =>
                    return Some(CheckerSnapshotCopy { source, constructor }),
                (left, right) if matches!(ty, ScalarType::Array { .. }) && (is_integer_type(left) || *left == ScalarType::Bool)
                    && left == right =>
                    return Some(CheckerSnapshotCopy { source, constructor }),
                _ => return None,
            }
        }
        None
    }

    #[cfg(feature = "internal-checker")]
    fn checker_snapshot_shape(
        &self, expression: &ScalarExpression, root: OccurrenceOrdinal,
        (ty, identity): (&ScalarType, &ReferenceBindingId), declarations: &CallDeclarationIndex<'_>,
    ) -> Option<super::checker_directive::CheckerSnapshotShape> {
        use super::checker_directive::{CheckerSnapshotLeaf, CheckerSnapshotNode, CheckerSnapshotOperand, CheckerSnapshotShape};
        struct Builder<'walk, 'input, 'typing> {
            walker: &'walk StructuralWalker<'input, 'typing>,
            identity: &'walk ReferenceBindingId,
            has_affine_leaf: bool,
            leaves: Vec<CheckerSnapshotLeaf>,
        }
        impl Builder<'_, '_, '_> {
            fn leaf(
                &mut self, expression: &ScalarExpression, root: OccurrenceOrdinal, ty: &ScalarType,
            ) -> Option<CheckerSnapshotNode> {
                if !is_integer_type(ty) && *ty != ScalarType::Bool { return None; }
                let operand = match expression {
                    ScalarExpression::Integer { .. }
                    | ScalarExpression::Unary { operator: super::UnaryOperator::Negate, .. } if is_integer_type(ty) => {
                        let value = super::checker_flow::concrete_integer_literal(expression)?;
                        if !super::typecheck::integer_literal_fits_type(&value, ty) { return None; }
                        CheckerSnapshotOperand::Literal(value.into_owned())
                    }
                    ScalarExpression::Boolean { value, .. } => CheckerSnapshotOperand::Literal(BigInt::from(u8::from(*value))),
                    ScalarExpression::Contextual { binding, .. } => CheckerSnapshotOperand::Binding(binding.clone()),
                    ScalarExpression::Name { .. } => {
                        let PlainNameFacts::Prepared(names) = &self.walker.plain_names else { return None; };
                        let PlainNameIdentity::Lexical(source) = names.get(&root)? else { return None; };
                        CheckerSnapshotOperand::Binding(source.clone())
                    }
                    ScalarExpression::Binary { .. } if is_integer_type(ty) => {
                        let (operator, [(left, left_literal), (right, right_literal)]) =
                            self.walker.simple_integer_operation(root, expression, false)?;
                        let (source, literal, source_on_left) = match (left_literal, right_literal) {
                            (None, Some(literal)) => (left, literal, true),
                            (Some(literal), None) => (right, literal, false),
                            _ => return None,
                        };
                        let PlainNameFacts::Prepared(names) = &self.walker.plain_names else { return None; };
                        let PlainNameIdentity::Lexical(source) = names.get(&source)? else { return None; };
                        self.has_affine_leaf = true;
                        CheckerSnapshotOperand::Affine {
                            source: source.clone(), operator, literal: literal.into_owned(), source_on_left,
                        }
                    }
                    _ => return None,
                };
                let index = self.leaves.len();
                let mut capture = self.identity.clone();
                capture.kind = ReferenceBindingKind::CheckerSnapshotField(index);
                self.leaves.push(CheckerSnapshotLeaf { span: expression_span(expression), ty: ty.clone(), capture, operand });
                Some(CheckerSnapshotNode::Leaf(index))
            }
        }
        enum Frame<'a> {
            Visit(&'a ScalarExpression, OccurrenceOrdinal, &'a ScalarType, bool),
            BuildArray(usize),
            BuildStruct(Box<str>, Vec<(usize, Box<str>)>),
        }
        let mut builder = Builder { walker: self, identity, has_affine_leaf: false, leaves: Vec::new() };
        let mut pending = vec![Frame::Visit(expression, root, ty, true)];
        let mut complete = Vec::new();
        while let Some(frame) = pending.pop() {
            match frame {
                Frame::Visit(expression, root, ty, is_root) => {
                    let actual = self.structure.checked_types.expressions.get(&root)?;
                    if let ScalarType::Array { element, length, .. } = ty {
                        let ScalarType::Array { length: actual_length, .. } = actual else { return None; };
                        let ScalarExpression::ArrayLiteral { elements, .. } = expression else { return None; };
                        if actual_length != length || u64::try_from(elements.len()).ok()? != *length
                            || (elements.is_empty() && !is_root)
                        { return None; }
                        // Walk canonical children instead of comparing nested
                        // aggregate type trees repeatedly at each layer.
                        pending.push(Frame::BuildArray(elements.len()));
                        for (position, expression) in elements.iter().enumerate().rev() {
                            let OccurrenceNode::Expression(ordinal) = *self.structure.edges.get(&(
                                OccurrenceParent::Expression(root), OccurrenceEdge::AggregateElement(position),
                            ))? else { return None; };
                            pending.push(Frame::Visit(expression, ordinal, element, false));
                        }
                        continue;
                    }
                    if actual != ty { return None; }
                    if let ScalarType::Struct(id) = ty {
                        let ScalarExpression::StructLiteral { fields, .. } = expression else { return None; };
                        let structure = *declarations.structs.get(id)?;
                        if fields.is_empty() || fields.len() != structure.fields.len() { return None; }
                        let mut visits = Vec::with_capacity(fields.len());
                        let mut names = Vec::with_capacity(fields.len());
                        for (position, field) in fields.iter().enumerate() {
                            let OccurrenceNode::Expression(ordinal) = *self.structure.edges.get(&(
                                OccurrenceParent::Expression(root), OccurrenceEdge::AggregateField(position),
                            ))? else { return None; };
                            let field_id = self.structure.literal_fields.get(&ordinal)?;
                            if &field_id.structure != id { return None; }
                            let declared = structure.fields.get(field_id.index)?;
                            if field.name != declared.name { return None; }
                            names.push((field_id.index, declared.name.as_str().into()));
                            visits.push(Frame::Visit(&field.value, ordinal, &declared.ty, false));
                        }
                        pending.push(Frame::BuildStruct(structure.name.as_str().into(), names));
                        pending.extend(visits.into_iter().rev());
                        continue;
                    }
                    complete.push(builder.leaf(expression, root, ty)?);
                }
                Frame::BuildArray(count) => {
                    let children = complete.split_off(complete.len().checked_sub(count)?);
                    complete.push(CheckerSnapshotNode::Array(children.into_boxed_slice()));
                }
                Frame::BuildStruct(name, names) => {
                    let children = complete.split_off(complete.len().checked_sub(names.len())?);
                    let mut fields = names.into_iter().zip(children).collect::<Vec<_>>();
                    fields.sort_unstable_by_key(|((index, _), _)| *index);
                    if fields.iter().enumerate().any(|(position, ((index, _), _))| position != *index) { return None; }
                    complete.push(CheckerSnapshotNode::Nominal { name,
                        fields: fields.into_iter().map(|((_, name), value)| (name, value)).collect(),
                    });
                }
            }
        }
        if complete.len() != 1 { return None; }
        let root = complete.pop()?;
        Some(CheckerSnapshotShape { has_affine_leaf: builder.has_affine_leaf, root, leaves: builder.leaves.into_boxed_slice() })
    }

    #[cfg(feature = "internal-checker")]
    fn record_checker_array_return(
        &mut self, expression: &ScalarExpression, occurrence: OccurrenceOrdinal,
        names: &BTreeMap<String, WalkBinding>, block_span: ByteSpan,
    ) {
        let WalkMode::Callable(callable) = &self.mode else { return; };
        if !callable.checker_fixed_array_output || !self.occurrence_typing.checker_directives_enabled() { return; }
        let Some(ty @ ScalarType::Array { element, .. }) = self.structure.checked_types.expressions.get(&occurrence)
            else { return; };
        if !is_integer_type(element) { return; }
        let resolver = callable.target_resolver;
        let result = match expression {
            ScalarExpression::Name { name, .. } => {
                let Some(binding) = names.get(name).filter(|binding| !binding.introduced_by_assignment) else { return; };
                let identity = binding.reference_id(resolver.source, resolver.function_span);
                if !matches!(&self.plain_names, PlainNameFacts::Prepared(prepared)
                    if prepared.get(&occurrence) == Some(&PlainNameIdentity::Lexical(identity)))
                {
                    return;
                }
                let Some(&key) = self.structure.checker_snapshot_bindings.get(&(binding.declaration_span, binding.block_span))
                    else { return; };
                let constructor = self.structure.checker_snapshot_copies.get(&key).map_or(key, |copy| copy.constructor);
                CheckerArrayReturn::Local { constructor }
            }
            ScalarExpression::ArrayLiteral { .. } => {
                let identity = WalkBinding {
                    declaration_span: expression_span(expression), block_span, introduced_by_assignment: false,
                }.reference_id(resolver.source, resolver.function_span);
                let Some(shape) = self.checker_snapshot_shape(
                    expression, occurrence, (ty, &identity), resolver.declarations,
                ) else { return; };
                CheckerArrayReturn::Constructor(shape)
            }
            _ => return,
        };
        self.structure.checker_array_returns.insert(occurrence, result);
    }

    fn block_item(
        &mut self,
        item: &ScalarBlockItem,
        role: ScalarBlockItemRole<'_>,
        position: BlockPosition,
        block_span: ByteSpan,
        scope: &mut WalkScope,
        initializer_statement: bool,
    ) -> Result<BlockItem, ReferenceAnalysisError> {
        let BlockPosition {
            block: ordinal,
            item: item_index,
        } = position;
        let parent = OccurrenceParent::Block(ordinal);
        let WalkScope { names, types } = scope;
        let kind = match item {
            ScalarBlockItem::LocalBinding(binding) => {
                BlockItemKind::Binding(self.binding_region(binding, position, block_span, scope)?)
            }
            ScalarBlockItem::Expression(expression) => {
                let edge = match &role {
                    ScalarBlockItemRole::Ordinary => {
                        OccurrenceEdge::ExpressionItem { item: item_index }
                    }
                    ScalarBlockItemRole::FinalOutput { output, .. } => {
                        OccurrenceEdge::FinalOutput {
                            item: item_index,
                            output: *output,
                        }
                    }
                };
                let producer = self.expression_at_with_initializer_statement(
                    expression,
                    names,
                    types,
                    parent,
                    edge,
                    initializer_statement && matches!(&role, ScalarBlockItemRole::Ordinary),
                )?;
                match role {
                    ScalarBlockItemRole::FinalOutput { output, metadata } => {
                        #[cfg(feature = "internal-checker")]
                        if output == 0 {
                            self.record_checker_array_return(expression, producer, names, block_span);
                        }
                        let mut slot = FinalOutputSlot {
                            item: item_index,
                            output,
                            expression: producer,
                            span: metadata.span,
                        };
                        if let Some(types) = self
                            .occurrence_typing
                            .take_tail_conditional_outputs(expression)
                        {
                            slot.span = expression_span(expression);
                            self.structure.blocks[ordinal.0]
                                .project_tail_outputs(slot, types.len());
                            assert!(self
                                .structure
                                .conditional_output_projections
                                .insert(producer, ConditionalOutputProjection { types })
                                .is_none());
                        }
                        BlockItemKind::FinalOutput(slot)
                    }
                    ScalarBlockItemRole::Ordinary => {
                        #[cfg(feature = "internal-checker")]
                        self.record_named_nested_scalar_route(producer, true);
                        BlockItemKind::Evaluation { expression: producer }
                    }
                }
            }
            ScalarBlockItem::Assignment(assignment) => {
                let mut evaluations = Vec::new();
                for (output, value) in assignment.rhs().evaluations() {
                    let expression = self.expression_at(
                        value,
                        names,
                        types,
                        parent,
                        OccurrenceEdge::AssignmentRhs {
                            item: item_index,
                            output,
                        },
                    )?;
                    evaluations.push(AssignmentEvaluation {
                        position: output,
                        expression,
                    });
                }
                let projections: Vec<AssignmentProjection> = assignment
                    .rhs()
                    .projected_outputs()
                    .map(|output| AssignmentProjection {
                        producer: evaluations[0],
                        output,
                    })
                    .collect();
                let mut module_outputs = match &mut self.mode {
                    WalkMode::ModuleInitialization { .. } => {
                        self.occurrence_typing.take_assignment(assignment)
                    }
                    _ => std::vec::IntoIter::default(),
                };
                let mut slots = Vec::new();
                for (destination, target) in assignment.targets.iter().enumerate() {
                    let place = self.place_at(
                        &target.place,
                        names,
                        types,
                        parent,
                        OccurrenceEdge::AssignmentDestination {
                            item: item_index,
                            destination,
                        },
                        ModuleStorageRole::Replace,
                    )?;
                    let replacement = match &self.mode {
                        WalkMode::StructuralOnly | WalkMode::CallableAllocationLength(_) => {
                            AssignmentReplacement::StructuralOnly
                        }
                        WalkMode::ModuleInitialization { .. } => module_outputs.next().map_or(
                            AssignmentReplacement::Missing,
                            AssignmentReplacement::Resolved,
                        ),
                        WalkMode::Callable(callable) => callable
                            .assignment_outputs
                            .get(&ResolvedAssignmentOutputId {
                                source: callable.target_resolver.source.clone(),
                                function_span: callable.target_resolver.function_span,
                                target_span: target.target_span,
                                output_index: destination,
                            })
                            .map_or(AssignmentReplacement::Missing, |ty| {
                                AssignmentReplacement::Resolved(ty.clone())
                            }),
                    };
                    slots.push(AssignmentSlot {
                        position: destination,
                        destination: place,
                        target_span: target.target_span,
                        replacement,
                    });
                }
                #[cfg(any(test, feature = "internal-checker"))]
                if self.occurrence_typing.checker_directives_enabled()
                    && matches!(self.mode, WalkMode::Callable(_))
                {
                    if let ([target], [slot], [evaluation], [value]) = (
                        assignment.targets.as_slice(), slots.as_slice(),
                        evaluations.as_slice(), assignment.values.as_slice(),
                    ) {
                        if let (ScalarPlace::Contextual { binding, ty, .. }, AssignmentReplacement::Resolved(replacement)) =
                            (&target.place, &slot.replacement)
                        {
                            if ty == replacement {
                                self.record_contextual_signed_literal(evaluation.expression, value, replacement);
                                #[cfg(feature = "internal-checker")]
                                if let Some(update) = self.contextual_counter_update(evaluation.expression, value, binding, replacement) {
                                    self.structure.checker_contextual_counter_updates.insert((ordinal, item_index), update);
                                    self.structure.checker_has_extended_scalar_local = true;
                                }
                                #[cfg(not(feature = "internal-checker"))]
                                let _ = binding;
                            }
                        }
                    }
                }
                #[cfg(feature = "internal-checker")]
                if self.occurrence_typing.checker_directives_enabled() {
                    let grouped = (|| {
                        let WalkMode::Callable(callable) = &self.mode else { return None; };
                        let [ScalarExpression::Call { arguments, .. }] = assignment.values.as_slice()
                            else { return None; };
                        let [evaluation] = evaluations.as_slice() else { return None; };
                        let call = evaluation.expression;
                        let signature = self.checked_call_signatures.get(&call)?;
                        if !self.structure.checker_direct_targets.contains_key(&call)
                            || slots.is_empty() || signature.outputs.outputs.len() <= 1
                            || signature.outputs.outputs.len() < slots.len() || projections.len() + 1 != slots.len()
                            || !projections.iter().enumerate().all(|(i, slot): (_, &AssignmentProjection)|
                                slot.output == i + 1 && slot.producer == *evaluation)
                        { return None; }
                        let resolver = callable.target_resolver;
                        let bindings = assignment.targets.iter().zip(&slots)
                            .zip(&signature.outputs.outputs).map(|((target, slot), output)| {
                                let AssignmentReplacement::Resolved(ty) = &slot.replacement else { return None; };
                                let ScalarPlace::Name { name, .. } = &target.place else { return None; };
                                if &output.ty != ty || !(is_integer_type(ty) || *ty == ScalarType::Bool) {
                                    return None;
                                }
                                Some((names.get(name)?.reference_id(resolver.source, resolver.function_span), ty.clone()))
                            }).collect::<Option<Vec<_>>>()?;
                        let arguments = self.checker_integer_call_argument_sites(arguments,call,signature,true)?;
                        Some(CheckerIntegerCallGroup { assignment: true, call, bindings, arguments })
                    })();
                    if let Some(group) = grouped {
                        self.structure.checker_integer_call_groups.insert((ordinal, item_index), group);
                    }
                }
                if let DirectDestinationFacts::Prepared(rows) = &mut self.direct_destinations {
                    let resolver = match &self.mode {
                        WalkMode::Callable(callable) => callable.target_resolver,
                        WalkMode::CallableAllocationLength(resolver) => *resolver,
                        _ => unreachable!("direct destinations are owned by a prepared callable"),
                    };
                    let mut introduced = BTreeMap::new();
                    for (target, slot) in assignment.targets.iter().zip(&slots) {
                        if let ScalarPlace::Contextual { binding, .. } = &target.place {
                            self.occurrences[slot.destination.0].requires_direct_destination = true;
                            rows.insert(slot.destination, DirectDestinationIdentity::Existing(binding.clone()));
                            continue;
                        }
                        let ScalarPlace::Name { name, .. } = &target.place else {
                            continue;
                        };
                        self.occurrences[slot.destination.0].requires_direct_destination = true;
                        let identity = if let Some(binding) =
                            introduced.get(name).or_else(|| names.get(name))
                        {
                            DirectDestinationIdentity::Existing(
                                binding.reference_id(resolver.source, resolver.function_span),
                            )
                        } else if let Some(span) =
                            resolver.declarations.value_token(resolver.source, name)
                        {
                            DirectDestinationIdentity::Module(SourceSpan::new(
                                resolver.source.clone(),
                                span,
                            ))
                        } else {
                            let binding = WalkBinding {
                                declaration_span: target.target_span,
                                block_span,
                                introduced_by_assignment: true,
                            };
                            let id = binding.reference_id(resolver.source, resolver.function_span);
                            introduced.insert(name.clone(), binding);
                            DirectDestinationIdentity::Introduce {
                                binding: id,
                                name: name.clone(),
                            }
                        };
                        assert!(rows.insert(slot.destination, identity).is_none());
                    }
                    if let ScalarExpression::Name { name, .. } = &assignment.value {
                        if let Some(ty) = types.get(name).cloned() {
                            types.extend(introduced.keys().map(|name| (name.clone(), ty.clone())));
                        }
                    }
                    names.extend(introduced);
                }
                if let WalkMode::ModuleInitialization {
                    source,
                    declarations,
                } = &self.mode
                {
                    for (target, slot) in assignment.targets.iter().zip(&slots) {
                        let ScalarPlace::Name { name, .. } = &target.place else {
                            continue;
                        };
                        self.occurrences[slot.destination.0].requires_direct_destination = true;
                        let identity = if let Some(storage) =
                            initializer_storage(name, names, source, declarations)
                        {
                            InitializationDestination::Existing(storage)
                        } else if let AssignmentReplacement::Resolved(ty) = &slot.replacement {
                            if ordinal == self.structure.root {
                                InitializationDestination::IntroduceModule(target.target_span)
                            } else {
                                let binding = WalkBinding {
                                    declaration_span: target.target_span,
                                    block_span,
                                    introduced_by_assignment: true,
                                };
                                types.insert(name.clone(), ty.clone());
                                names.insert(name.clone(), binding);
                                InitializationDestination::Introduce(binding.initializer_id())
                            }
                        } else {
                            continue;
                        };
                        self.initialization_identities
                            .destinations
                            .insert(slot.destination, identity);
                    }
                }
                #[cfg(feature = "internal-checker")]
                if self.occurrence_typing.checker_directives_enabled()
                    && matches!(self.mode,WalkMode::Callable(_)) && projections.is_empty()
                {
                    if let ([source],[target]) = (evaluations.as_slice(),slots.as_slice()) {
                        if let Some(cell)=self.local_integer_array_cell(target.destination) {
                            if let (Some(array),AssignmentReplacement::Resolved(ty)) =
                                (self.structure.checker_local_integer_arrays.get(&cell.owner),&target.replacement)
                            {
                                if &array.element==ty && self.structure.checked_types.expressions.get(&source.expression)==Some(ty) {
                                    self.structure.checker_local_integer_array_writes.insert(
                                        (ordinal,item_index),(cell,source.expression));
                                }
                            }
                        }
                    }
                }
                assert!(self
                    .assignments
                    .insert(
                        (ordinal, item_index),
                        AssignmentGroup::new(
                            assignment.span,
                            evaluations,
                            projections,
                            slots,
                            BlockPosition {
                                block: ordinal,
                                item: item_index + 1
                            },
                        ),
                    )
                    .is_none());
                if matches!(&self.direct_destinations, DirectDestinationFacts::Raw)
                    && matches!(
                        &self.mode,
                        WalkMode::Callable(_) | WalkMode::CallableAllocationLength(_)
                    )
                {
                    for target in &assignment.targets {
                        if let ScalarPlace::Name { name, .. } = &target.place {
                            if !names.contains_key(name) {
                                if let ScalarExpression::Name { name: source, .. } =
                                    &assignment.value
                                {
                                    if let Some(ty) = types.get(source).cloned() {
                                        types.insert(name.clone(), ty);
                                    }
                                }
                                names.insert(
                                    name.clone(),
                                    WalkBinding {
                                        declaration_span: target.target_span,
                                        block_span,
                                        introduced_by_assignment: true,
                                    },
                                );
                            }
                        }
                    }
                }
                BlockItemKind::Assignment { group: position }
            }
        };
        Ok(BlockItem {
            position: item_index,
            kind,
        })
    }
}

fn resolve_module_call_sites(
    source: &SourceIdentity,
    items: &[ScalarItem],
    namespace_bindings: &[ScalarNamespaceBinding],
    declarations: &CallDeclarationIndex<'_>,
    assignment_outputs: &HashMap<ResolvedAssignmentOutputId, ScalarType>,
    select_executable_calls: bool,
    mut occurrence_typing: PreparationOccurrenceTyping,
) -> Result<ModuleCallSites, ReferenceAnalysisError> {
    #[cfg(test)]
    stage_observations::record_call_sites();
    let mut functions = BTreeMap::new();
    for (index, item) in items.iter().enumerate() {
        if let ScalarItem::Function(function) = item {
            let mut calls = resolve_function_call_sites(
                source,
                function,
                declarations,
                assignment_outputs,
                select_executable_calls,
                &mut occurrence_typing,
            )?;
            if select_executable_calls {
                calls.self_tail_candidates = self_tail::select(source, function, &calls);
            }
            functions.insert(index, calls);
        }
    }
    let mut initialization = module_initialization_region(source, items, namespace_bindings);
    let initialization_mode = if select_executable_calls {
        WalkMode::ModuleInitialization {
            source,
            declarations,
        }
    } else {
        WalkMode::StructuralOnly
    };
    initialization.detail =
        ModuleInitializationDetail::Occurrences(Box::new(walk_module_initialization(
            &initialization,
            items,
            initialization_mode,
            &mut occurrence_typing,
        )?));
    let calls = ModuleCallSites {
        functions,
        initialization,
    };
    if select_executable_calls {
        occurrence_obligations::validate_module(&calls)?;
    }
    Ok(calls)
}

fn walk_module_initialization(
    region: &ModuleInitializationRegion,
    items: &[ScalarItem],
    initialization_mode: WalkMode<'_>,
    occurrence_typing: &mut PreparationOccurrenceTyping,
) -> Result<ModuleInitializationTopology, ReferenceAnalysisError> {
    let mut walker =
        StructuralWalker::new(initialization_mode, ByteSpan::new(0, 0), occurrence_typing);
    let root = walker.structure.root;
    let mut block_items = Vec::new();
    let mut extent: Option<ByteSpan> = None;
    let mut last_install = None;
    for step in &region.steps {
        let previous_install = last_install.take();
        walker.initialization_item = step.item;
        let position = BlockPosition {
            block: root,
            item: step.item,
        };
        let span = match (&step.kind, &items[step.item]) {
            (
                ModuleInitializationStepKind::NamespaceDispatch { .. },
                ScalarItem::Namespace(namespace),
            ) => namespace.span,
            (ModuleInitializationStepKind::BindingInitialization, ScalarItem::Binding(binding)) => {
                let binding_region = walker.binding_region(
                    binding,
                    position,
                    binding.span,
                    &mut WalkScope::default(),
                )?;
                if let (WalkMode::ModuleInitialization { source, declarations },
                    BindingInitialization::Outputs(outputs), [receiver]) =
                    (&walker.mode, &binding_region.initialization, binding.receivers.as_slice())
                {
                    if outputs.secondary.is_empty() {
                        if let Some(signature) = walker.checked_call_signatures.get(&outputs.primary) {
                            if matches!(signature.outputs.outputs.as_slice(), [out] if out.ty == receiver.ty)
                                && matches!(&receiver.ty, ScalarType::Struct(id)
                                    if declarations.structs.get(id).is_some_and(|definition| definition.copy_policy == CopyPolicy::Move))
                                && matches!(walker.initialization_call_targets.get(&outputs.primary),
                                    Some(ModuleInitializationCallTarget::Direct { .. }))
                            {
                                walker.structure.module_storage_installs.insert(step.item, ModuleStorageInstall {
                                    storage: SourceSpan::new((*source).clone(), receiver.name_span),
                                    producer: outputs.primary,
                                    consumer: None,
                                });
                                last_install = Some(step.item);
                            }
                        }
                    }
                }
                block_items.push(BlockItem {
                    position: position.item,
                    kind: BlockItemKind::Binding(binding_region),
                });
                binding.span
            }
            (ModuleInitializationStepKind::ExecutableItem, ScalarItem::Executable(item)) => {
                let span = match item {
                    ScalarBlockItem::LocalBinding(binding) => binding.span,
                    ScalarBlockItem::Expression(expression) => expression_span(expression),
                    ScalarBlockItem::Assignment(assignment) => assignment.span,
                };
                let initializer_statement = matches!(&walker.mode, WalkMode::ModuleInitialization { .. });
                let node = walker.block_item(
                    item,
                    ScalarBlockItemRole::Ordinary,
                    position,
                    span,
                    &mut WalkScope::default(),
                    initializer_statement,
                )?;
                if let (Some(previous), BlockItemKind::Evaluation { expression: consumer }) =
                    (previous_install, &node.kind)
                {
                    let install = &walker.structure.module_storage_installs[&previous];
                    if let (Some(ModuleInitializationCallTarget::Direct { .. }),
                        Some(signature), Some(OccurrenceNode::Expression(argument))) =
                        (walker.initialization_call_targets.get(consumer),
                         walker.checked_call_signatures.get(consumer),
                         walker.structure.edges.get(&(OccurrenceParent::Expression(*consumer), OccurrenceEdge::CallArgument(0))))
                    {
                        let exact = matches!(signature.parameters.as_slice(), [parameter]
                            if walker.structure.checked_types.expressions.get(argument) == Some(parameter)
                            && walker.checked_call_signatures[&install.producer].outputs.outputs[0].ty == *parameter);
                        if exact && walker.structure.module_storage_uses.get(&install.storage).is_some_and(|uses|
                            uses.last() == Some(&(*argument, ModuleStorageRole::Argument { call: *consumer, slot: 0 })))
                        {
                            walker.structure.module_storage_installs.get_mut(&previous).expect("adjacent owning module storage").consumer = Some(*consumer);
                        }
                    }
                }
                block_items.push(node);
                span
            }
            _ => unreachable!("dispatch derives from this exact item slice"),
        };
        extent = Some(match extent {
            Some(previous) => {
                ByteSpan::new(previous.start.min(span.start), previous.end.max(span.end))
            }
            None => span,
        });
    }
    let root_block = &mut walker.structure.blocks[root.0];
    if let Some(span) = extent {
        root_block.span = span;
    }
    root_block.items = block_items;
    Ok(ModuleInitializationTopology {
        structure: walker.structure,
        occurrences: walker.occurrences,
        calls: walker.structural_calls,
        call_targets: walker.initialization_call_targets,
        legacy_reservations: walker.initialization_reservations,
        checked_call_signatures: walker.checked_call_signatures,
        identities: walker.initialization_identities,
        callable_escapes: walker.callable_escapes,
        assignments: walker.assignments,
        conditionals: walker.conditionals,
        #[cfg(any(test, feature = "internal-checker"))]
        initializer_predicates: walker.initializer_predicates,
        short_circuits: walker.short_circuits,
    })
}

#[cfg(test)]
pub(super) fn test_function_call_sites(
    source: &SourceIdentity,
    function: &ScalarFunction,
    assignment_outputs: &HashMap<ResolvedAssignmentOutputId, ScalarType>,
) -> FunctionCallSites {
    resolve_function_call_sites(
        source,
        function,
        &CallDeclarationIndex::default(),
        assignment_outputs,
        false,
        &mut PreparationOccurrenceTyping::default(),
    )
    .expect("test callable without call declarations")
}

fn resolve_function_call_sites(
    source: &SourceIdentity,
    function: &ScalarFunction,
    declarations: &CallDeclarationIndex<'_>,
    assignment_outputs: &HashMap<ResolvedAssignmentOutputId, ScalarType>,
    prepared: bool,
    occurrence_typing: &mut PreparationOccurrenceTyping,
) -> Result<FunctionCallSites, ReferenceAnalysisError> {
    let mut arms = Vec::new();
    for arm in &function.overload_arms {
        arms.push(resolve_function_call_sites(
            source,
            arm,
            declarations,
            assignment_outputs,
            prepared,
            occurrence_typing,
        )?);
    }
    let callable = CallableWalk {
        target_resolver: CallableTargetResolver {
            source,
            function_span: function.span,
            declarations,
        },
        #[cfg(feature = "internal-checker")]
        checker_name_span: function.name_span,
        #[cfg(feature = "internal-checker")]
        checker_scalar_route: declarations.nested_scalar_caller(source, function),
        #[cfg(feature = "internal-checker")]
        checker_fixed_array_output: declarations.checker_proof_targets.contains(&(source, function.name_span))
            && matches!(&function.signature, ScalarType::Callable { outputs, .. }
            if matches!(outputs.outputs.as_slice(), [out]
                if matches!(out.ty, ScalarType::Array { ref element, .. } if is_integer_type(element)))),
        prepared,
        assignment_outputs,
        sites: Vec::new(),
        site_by_span: BTreeMap::new(),
        call_occurrences: Vec::new(),
        declared_unsafe_calls: BTreeSet::new(),
        overload_reservation_sites: Vec::new(),
        query_allocation_outputs: HashMap::new(),
    };
    let mut resolver = StructuralWalker::new(
        WalkMode::Callable(callable),
        function.body.span,
        occurrence_typing,
    );
    let mut parameter_names = BTreeMap::new();
    let mut parameter_types = BTreeMap::new();
    let ScalarType::Callable {
        parameters,
        outputs,
    } = &function.signature
    else {
        unreachable!("validated function signature")
    };
    let parameters = function
        .parameters
        .iter()
        .zip(&function.parameter_spans)
        .enumerate()
        .map(|(ordinal, (name, span))| ParameterSlot {
            ordinal,
            name: name.clone(),
            span: *span,
            ty: parameters[ordinal].clone(),
        })
        .collect::<Vec<_>>();
    #[cfg(any(test, feature = "internal-checker"))]
    let mut checker_parameter_bindings = resolver
        .occurrence_typing
        .checker_directives_enabled()
        .then(|| Vec::with_capacity(parameters.len()));
    for slot in &parameters {
        let binding = WalkBinding {
            declaration_span: slot.span,
            block_span: function.body.span,
            introduced_by_assignment: false,
        };
        #[cfg(any(test, feature = "internal-checker"))]
        if let Some(bindings) = &mut checker_parameter_bindings {
            bindings.push(binding.reference_id(source, function.span));
        }
        parameter_types.insert(slot.name.clone(), slot.ty.clone());
        parameter_names.insert(slot.name.clone(), binding);
    }
    let root = resolver.structure.root;
    resolver.block_items(&function.body, &parameter_names, &parameter_types, root, false)?;
    let root_conditional = resolver.structure.blocks[root.0]
        .items
        .last()
        .and_then(|item| match &item.kind {
            BlockItemKind::FinalOutput(slot) => resolver
                .structure
                .conditional_output_projections
                .get(&slot.expression),
            _ => None,
        });
    let root_output = |(output, ty): (usize, &ScalarType)| RootOutputType {
        output,
        ty: ty.clone(),
    };
    let root_outputs = match root_conditional {
        Some(row) => row.types.iter().enumerate().map(root_output).collect(),
        None => function
            .body
            .final_output_values
            .iter()
            .map(|value| &value.ty)
            .enumerate()
            .map(root_output)
            .collect(),
    };
    let boundary = CallableBoundary {
        parameters,
        #[cfg(any(test, feature = "internal-checker"))]
        checker_parameter_bindings,
        #[cfg(feature = "internal-checker")]
        checker_group_entry_captures: Vec::new(),
        results: outputs
            .outputs
            .iter()
            .enumerate()
            .map(|(ordinal, output)| DeclaredResultSlot {
                ordinal,
                span: output.span,
                ty: output.ty.clone(),
            })
            .collect(),
        root_outputs,
        generics: function.generic_parameters.clone(),
    };
    let WalkMode::Callable(callable) = resolver.mode else {
        unreachable!("callable structural traversal")
    };
    #[allow(unused_mut)]
    let mut calls = FunctionCallSites {
        boundary,
        #[cfg(feature = "internal-checker")]
        checker_callback_relay: None,
        #[cfg(any(test, feature = "internal-checker"))]
        contextual_owner: (function.span, function.name_span),
        #[cfg(any(test, feature = "internal-checker"))]
        contextual_formal: None,
        #[cfg(any(test, feature = "internal-checker"))]
        contextual_calls: None,
        sites: callable.sites,
        arms,
        occurrences: resolver.occurrences,
        call_occurrences: callable.call_occurrences,
        declared_unsafe_calls: callable.declared_unsafe_calls,
        callable_escapes: resolver.callable_escapes,
        overload_reservation_sites: callable.overload_reservation_sites,
        self_tail_candidates: Vec::new(),
        allocation_length_calls: resolver.structural_calls,
        allocation_length_call_targets: resolver.allocation_length_call_targets,
        checked_call_signatures: resolver.checked_call_signatures,
        plain_names: resolver.plain_names,
        named_place_roots: resolver.named_place_roots,
        direct_destinations: resolver.direct_destinations,
        members: resolver.members,
        query_allocation_outputs: callable.query_allocation_outputs,
        structure: resolver.structure,
        assignments: resolver.assignments,
        conditionals: resolver.conditionals,
        short_circuits: resolver.short_circuits,
    };
    #[cfg(feature = "internal-checker")]
    if calls.boundary.results.len()>1 && !calls.assignments.is_empty() {
        let mut captures=Vec::new();
        for (index,formal) in calls.boundary.checker_parameter_bindings.iter().flatten().enumerate() {
            if calls.assignments.keys().any(|&(block,item)|
                super::checker_flow::checked_scalar_assignment(&calls,super::control::BlockPosition {block,item})
                    .is_some_and(|(destination,..)| destination == formal)) {
                captures.push((index,ReferenceBindingId {
                    kind: ReferenceBindingKind::CheckerSnapshotField(0), ..formal.clone()
                }));
            }
        }
        calls.boundary.checker_group_entry_captures=captures;
    }
    #[cfg(feature = "internal-checker")]
    if calls.boundary.checker_parameter_bindings.is_some() {
        calls.checker_callback_relay = calls.prepare_callback_relay(source,function.span);
    }
    #[cfg(feature = "internal-checker")]
    if let Some(NestedScalarCaller { owner, callees, .. }) = callable.checker_scalar_route {
        if !callees.is_empty() && calls.checker_named_route_frame() {
            // The exact cursor consumes these bound or executable call
            // receipts; no second syntax or call occurrence walk.
            let mut routes = declarations.nested_scalar_routes.borrow_mut();
            for callee in callees {
                routes.callers.entry(callee).or_default().push(owner);
            }
        }
    }
    Ok(calls)
}

#[cfg(test)]
pub(super) fn record_module_reference_origins(
    source: &SourceIdentity,
    items: &mut [ScalarItem],
    call_sites: &ModuleCallSites,
    structs: &[ScalarStruct],
    enums: &[ScalarEnum],
) -> Vec<ReferenceAnalysisError> {
    let (updates, errors) =
        derive_module_reference_origins(source, items, call_sites, structs, enums, false);
    install_module_reference_results(items, updates);
    errors
}

fn derive_module_reference_origins(
    source: &SourceIdentity,
    items: &[ScalarItem],
    call_sites: &ModuleCallSites,
    structs: &[ScalarStruct],
    enums: &[ScalarEnum],
    capture_call_points: bool,
) -> (
    Vec<(usize, FunctionReferenceResult)>,
    Vec<ReferenceAnalysisError>,
) {
    #[cfg(test)]
    stage_observations::record_reference_origins();
    let module_names = items
        .iter()
        .filter_map(|item| match item {
            ScalarItem::Binding(binding) => Some(binding.name.clone()),
            ScalarItem::Function(function) => Some(function.name.clone()),
            ScalarItem::Namespace(namespace) => Some(namespace.binding.clone()),
            ScalarItem::Extern(extern_decl) => Some(extern_decl.binding.clone()),
            ScalarItem::Executable(_) => None,
        })
        .collect::<HashSet<_>>();
    let mut errors = Vec::new();
    let mut updates = Vec::new();
    for (index, item) in items.iter().enumerate() {
        if let ScalarItem::Function(function) = item {
            updates.push((
                index,
                derive_function_reference_result(
                    source,
                    function,
                    &module_names,
                    &call_sites.functions[&index],
                    structs,
                    enums,
                    capture_call_points,
                    &mut errors,
                ),
            ));
        }
    }
    (updates, errors)
}

fn install_module_reference_results(
    items: &mut [ScalarItem],
    updates: Vec<(usize, FunctionReferenceResult)>,
) {
    for (index, result) in updates {
        let ScalarItem::Function(function) = &mut items[index] else {
            unreachable!("function result ordinal")
        };
        result.install(function);
    }
}

#[cfg(test)]
pub(super) fn record_project_reference_origins(
    modules: &mut [ScalarModule],
    call_sites: &ProjectCallSiteResults,
) -> Vec<ReferenceAnalysisError> {
    analyze_project_references(modules, call_sites).install(modules)
}

pub(super) struct ProjectReferenceResults {
    updates: Vec<(usize, Vec<(usize, FunctionReferenceResult)>)>,
    errors: Vec<ReferenceAnalysisError>,
}

impl ProjectReferenceResults {
    pub(super) fn errors(&self) -> &[ReferenceAnalysisError] {
        &self.errors
    }

    pub(super) fn reference_cfg(
        &self,
        module_ordinal: usize,
        item_ordinal: usize,
        arm_index: Option<usize>,
    ) -> Option<&ScalarReferenceCfg> {
        Some(
            &self
                .function_result(module_ordinal, item_ordinal, arm_index)?
                .cfg,
        )
    }

    #[cfg(any(test, feature = "internal-checker"))]
    #[allow(dead_code)]
    pub(super) fn pointer_entry_wrapping_write<'a>(
        &'a self, modules: &'a [ScalarModule], calls: &'a ProjectCallSiteResults,
        module: usize, item: usize,
    ) -> Option<pointer_entry::EntryPointeeWrite<'a>> {
        if calls.function_body(module, item, None)?.boundary.parameters.len() != 1 { return None; }
        self.pointer_entry_wrapping_effects(modules, calls, module, item)?.pop()
    }

    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) fn pointer_entry_wrapping_effects<'a>(
        &'a self, modules: &'a [ScalarModule], calls: &'a ProjectCallSiteResults,
        module: usize, item: usize,
    ) -> Option<Vec<pointer_entry::EntryPointeeWrite<'a>>> {
        if !self.errors.is_empty() { return None; }
        let source = modules.get(module)?;
        let ScalarItem::Function(function) = source.items.get(item)? else { return None; };
        let body = calls.function_body(module, item, None)?;
        let result = self.function_result(module, item, None)?;
        pointer_entry::checked_effects(&source.source, function, body, &result.cfg, &result.proof_points)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn pointer_entry_bool_effects<'a>(
        &'a self, modules: &'a [ScalarModule], calls: &'a ProjectCallSiteResults,
        module: usize, item: usize,
    ) -> Option<[pointer_entry::EntryPointeeWrite<'a>; 2]> {
        if !self.errors.is_empty() { return None; }
        let source = modules.get(module)?;
        let ScalarItem::Function(function) = source.items.get(item)? else { return None; };
        let body = calls.function_body(module, item, None)?;
        let result = self.function_result(module, item, None)?;
        pointer_entry::checked_bool_effects(&source.source, function, body, &result.cfg, &result.proof_points)
    }

    #[cfg(any(test, feature = "internal-checker"))]
    #[allow(dead_code)]
    pub(super) fn pointer_caller_effect<'a>(
        &'a self, modules: &'a [ScalarModule], calls: &'a ProjectCallSiteResults,
        module: usize, caller: usize, callee: usize, claimed: &BigInt, wanted: Option<OccurrenceOrdinal>,
    ) -> Option<pointer_call::CallerPointeeEffect<'a>> {
        self.pointer_caller_effects(modules, calls, module, caller, callee, &[claimed], wanted, None)?.pop()
    }

    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) fn pointer_caller_effects<'a>(
        &'a self, modules: &'a [ScalarModule], calls: &'a ProjectCallSiteResults,
        module: usize, caller: usize, callee: usize, claimed: &[&BigInt], wanted: Option<OccurrenceOrdinal>, guard: Option<bool>,
    ) -> Option<Vec<pointer_call::CallerPointeeEffect<'a>>> {
        let updates = if let Some(admitted) = guard {
            #[cfg(feature = "internal-checker")]
            {
                let effects = self.pointer_entry_bool_effects(modules, calls, module, callee)?;
                vec![effects.into_iter().nth(usize::from(admitted))?]
            }
            #[cfg(not(feature = "internal-checker"))]
            { let _ = admitted; return None; }
        } else {
            self.pointer_entry_wrapping_effects(modules, calls, module, callee)?
        };
        let owner = modules.get(module)?;
        let ScalarItem::Function(declaration) = owner.items.get(callee)? else { return None; };
        let ScalarItem::Function(function) = owner.items.get(caller)? else { return None; };
        let body = calls.function_body(module, caller, None)?;
        let result = self.function_result(module, caller, None)?;
        pointer_call::checked(&owner.source, declaration.name_span, function, body, &result.cfg,
            &result.proof_points, &updates, claimed, wanted, guard)
    }

    pub(super) fn callable_point_facts(
        &self,
        module: usize,
        item: usize,
        arm: Option<usize>,
    ) -> Option<&CallablePointFacts> {
        Some(&self.function_result(module, item, arm)?.proof_points)
    }

    fn function_result(
        &self,
        module_ordinal: usize,
        item_ordinal: usize,
        arm_index: Option<usize>,
    ) -> Option<&FunctionReferenceResult> {
        let module = self
            .updates
            .binary_search_by_key(&module_ordinal, |(ordinal, _)| *ordinal)
            .ok()?;
        let items = &self.updates[module].1;
        let item = items
            .binary_search_by_key(&item_ordinal, |(ordinal, _)| *ordinal)
            .ok()?;
        let result = &items[item].1;
        let body = match arm_index {
            Some(arm) => result.arms.get(arm)?,
            None => result,
        };
        Some(body)
    }

    pub(super) fn install(self, modules: &mut [ScalarModule]) -> Vec<ReferenceAnalysisError> {
        for (index, results) in self.updates {
            install_module_reference_results(&mut modules[index].items, results);
        }
        self.errors
    }
}

pub(super) fn analyze_project_references(
    modules: &[ScalarModule],
    call_sites: &ProjectCallSiteResults,
) -> ProjectReferenceResults {
    analyze_project_references_with_call_points(modules, call_sites, false)
}

pub(super) fn analyze_project_references_with_call_points(
    modules: &[ScalarModule],
    call_sites: &ProjectCallSiteResults,
    capture_call_points: bool,
) -> ProjectReferenceResults {
    let (mut updates, mut errors, inventory) =
        derive_and_converge_project_references(modules, call_sites, capture_call_points);
    if errors.is_empty() && !modules.is_empty() {
        let (structs, enums) =
            inventory.expect("successful module call lookup built aggregate inventory");
        let mut views = updates
            .iter_mut()
            .map(|(index, results)| ModuleReferenceView {
                source: &modules[*index].source,
                items: &modules[*index].items,
                results,
            })
            .collect::<Vec<_>>();
        errors.extend(specialize_reference_results(&mut views, &structs, &enums));
    }
    ProjectReferenceResults { updates, errors }
}

fn derive_and_converge_project_references(
    modules: &[ScalarModule],
    call_sites: &ProjectCallSiteResults,
    capture_call_points: bool,
) -> (
    Vec<(usize, Vec<(usize, FunctionReferenceResult)>)>,
    Vec<ReferenceAnalysisError>,
    Option<(Vec<ScalarStruct>, Vec<ScalarEnum>)>,
) {
    let (mut updates, mut errors, inventory) =
        derive_project_reference_origins(modules, call_sites, capture_call_points);
    if errors.is_empty() {
        let mut views = updates
            .iter_mut()
            .map(|(index, results)| ModuleReferenceView {
                source: &modules[*index].source,
                items: &modules[*index].items,
                results,
            })
            .collect::<Vec<_>>();
        errors.extend(resolve_reference_output_contracts(&mut views));
    }
    (updates, errors, inventory)
}

fn derive_project_reference_origins(
    modules: &[ScalarModule],
    call_sites: &ProjectCallSiteResults,
    capture_call_points: bool,
) -> (
    Vec<(usize, Vec<(usize, FunctionReferenceResult)>)>,
    Vec<ReferenceAnalysisError>,
    Option<(Vec<ScalarStruct>, Vec<ScalarEnum>)>,
) {
    let mut inventory = None;
    let mut updates = Vec::new();
    let mut errors = Vec::new();
    for (index, (module, calls)) in modules.iter().zip(&call_sites.modules).enumerate() {
        match calls {
            Ok(sites) => {
                let (structs, enums) = inventory.get_or_insert_with(|| {
                    (
                        modules
                            .iter()
                            .flat_map(|module| module.structs.iter().cloned())
                            .collect::<Vec<_>>(),
                        modules
                            .iter()
                            .flat_map(|module| module.enums.iter().cloned())
                            .collect::<Vec<_>>(),
                    )
                });
                let (results, current_errors) = derive_module_reference_origins(
                    &module.source,
                    &module.items,
                    sites,
                    structs,
                    enums,
                    capture_call_points,
                );
                updates.push((index, results));
                errors.extend(current_errors);
            }
            Err(error) => errors.push(error.clone()),
        }
    }
    (updates, errors, inventory)
}

struct ModuleReferenceView<'a> {
    source: &'a SourceIdentity,
    items: &'a [ScalarItem],
    results: &'a mut [(usize, FunctionReferenceResult)],
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum ReferenceCallableBody {
    Declaration,
    Overload(usize),
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ReferenceOutputContract<'a> {
    source: &'a SourceIdentity,
    declaration_span: ByteSpan,
    body: ReferenceCallableBody,
    output: usize,
    origins: Vec<ReferenceOrigin>,
    independent_static: bool,
}

struct ReferenceOutputContractMatch {
    first: usize,
    unique: bool,
}

type ReferenceContractKey = (ByteSpan, ReferenceCallableBody, usize);

#[derive(Default)]
struct ReferenceOutputContracts<'a> {
    rows: Vec<ReferenceOutputContract<'a>>,
    by_source: HashMap<&'a SourceIdentity, HashMap<ReferenceContractKey, ReferenceOutputContractMatch>>,
}

impl<'a> ReferenceOutputContracts<'a> {
    fn new(rows: Vec<ReferenceOutputContract<'a>>) -> Self {
        let mut by_source = HashMap::new();
        for (index, row) in rows.iter().enumerate() {
            by_source.entry(row.source).or_insert_with(HashMap::new)
                .entry((row.declaration_span, row.body, row.output))
                .and_modify(|found: &mut ReferenceOutputContractMatch| found.unique = false)
                .or_insert(ReferenceOutputContractMatch { first: index, unique: true });
        }
        Self { rows, by_source }
    }

    fn find(
        &self,
        source: &SourceIdentity,
        declaration_span: ByteSpan,
        selection: &ConcreteCallSelection,
        output: usize,
    ) -> Option<(&ReferenceOutputContract<'a>, bool)> {
        let body = match selection {
            ConcreteCallSelection::Declaration => ReferenceCallableBody::Declaration,
            ConcreteCallSelection::Overload(arm) => ReferenceCallableBody::Overload(arm.arm_index),
        };
        let found = self.by_source.get(source)?.get(&(declaration_span, body, output))?;
        Some((&self.rows[found.first], found.unique))
    }
}

#[derive(Default)]
struct ReferenceContractReplay {
    module_calls: Vec<CfgPointId>,
    errors: Vec<ReferenceAnalysisError>,
    #[cfg(test)]
    transfers: usize,
}

fn collect_function_output_contracts<'a>(
    source: &'a SourceIdentity,
    result: &mut FunctionReferenceResult,
    declaration_span: ByteSpan,
    body: ReferenceCallableBody,
    contracts: &mut Vec<ReferenceOutputContract<'a>>,
) {
    let mut independent = !result.aggregate.checked_result_origins.is_empty();
    let mut saw_checked = false;
    let mut checked_successor_result = result.aggregate.checked_successor_contract;
    let mut raw_read_forward_result = result.aggregate.raw_read_forward_contract;
    let start = contracts.len();
    for &CheckedContractReturn { point, output, value_point } in &result.checked_contract_returns {
        let point = &result.cfg.points[point.0];
        if checked_successor_result || raw_read_forward_result {
            let exact_forward = !saw_checked && output == 0
                && point.possible_origins.as_ref().is_some_and(|origins| !origins.is_empty()
                    && result.cfg.points[value_point.0].possible_origins.as_ref() == Some(origins));
            checked_successor_result &= exact_forward
                && result.aggregate.checked_successor_candidate == Some(value_point);
            raw_read_forward_result &= exact_forward
                && result.aggregate.raw_read_forward_candidate == Some(value_point);
        }
        saw_checked = true;
        let Some(origins) = &point.possible_origins else {
            independent = false;
            continue;
        };
        independent = independent && output == 0 && !origins.is_empty();
        contracts.push(ReferenceOutputContract {
            source,
            declaration_span,
            body,
            output,
            origins: origins
                .iter()
                .map(|id| {
                    independent = independent && result.aggregate.checked_result_origins.contains(id);
                    result.cfg.facts[id.0].clone()
                })
                .collect(),
            independent_static: false,
        });
    }
    result.aggregate.independent_checked_result = saw_checked && independent;
    result.aggregate.checked_successor_result = saw_checked && checked_successor_result;
    result.aggregate.raw_read_forward_result = saw_checked && raw_read_forward_result;
    if result.aggregate.independent_checked_result && contracts.len() == start + 1 {
        contracts[start].independent_static = true;
    }
    for (index, arm) in result.arms.iter_mut().enumerate() {
        collect_function_output_contracts(
            source,
            arm,
            declaration_span,
            ReferenceCallableBody::Overload(index),
            contracts,
        );
    }
}

fn reset_contract_replay_points(live: &mut Vec<ReferenceFlowPoint>, pristine: &[ReferenceFlowPoint]) {
    if live.len() != pristine.len() {
        *live = pristine.to_vec();
        return;
    }
    for (live, pristine) in live.iter_mut().zip(pristine) {
        if live.id == pristine.id && matches!((&live.kind, &pristine.kind),
            (CfgPointKind::Evaluate(_), CfgPointKind::Evaluate(_))
            | (CfgPointKind::Call { .. }, CfgPointKind::Call { .. })
            | (CfgPointKind::Branch { .. }, CfgPointKind::Branch { .. }))
        {
            live.possible_origins.clone_from(&pristine.possible_origins);
        } else {
            live.clone_from(pristine);
        }
    }
}

#[cfg(test)]
#[test]
fn contract_replay_reset_reuses_matching_immutable_structure() {
    let source = SourceIdentity::new("project".into(), "package".into(), "metadata".into(), "r1".into());
    let span = ByteSpan::new(0, 10);
    let point = |kind| ReferenceFlowPoint {
        id: CfgPointId(0), kind, source_span: SourceSpan::new(source.clone(), span),
        scope: ReferenceScopeId(0), possible_origins: None, successors: vec![CfgPointId(1)],
    };
    let branch = point(CfgPointKind::Branch { condition: ScalarExpression::Boolean { value: true, span } });
    let pristine = [branch.clone()];
    let mut live = vec![branch];
    live[0].possible_origins = Some(BTreeSet::from([ReferenceOriginId(0)]));
    let successors = live[0].successors.as_ptr();
    reset_contract_replay_points(&mut live, &pristine);
    assert_eq!(live[0].successors.as_ptr(), successors);
    assert_eq!(live.as_slice(), &pristine);

    live[0].id = CfgPointId(2);
    live[0].kind = CfgPointKind::Branch { condition: ScalarExpression::Boolean { value: false, span } };
    reset_contract_replay_points(&mut live, &pristine);
    assert_eq!(live.as_slice(), &pristine);

    live[0].kind = CfgPointKind::Evaluate(ScalarExpression::Boolean { value: false, span });
    reset_contract_replay_points(&mut live, &pristine);
    assert_eq!(live.as_slice(), &pristine);

    live.push(point(CfgPointKind::ScopeExit));
    reset_contract_replay_points(&mut live, &pristine);
    assert_eq!(live.as_slice(), &pristine);

    let evaluated = [point(CfgPointKind::Evaluate(ScalarExpression::Unary {
        operator: UnaryOperator::LogicalNot,
        operand: Box::new(ScalarExpression::Boolean { value: true, span }),
        span,
    }))];
    live[0] = evaluated[0].clone();
    live[0].possible_origins = Some(BTreeSet::from([ReferenceOriginId(0)]));
    let operand_pointer = |point: &ReferenceFlowPoint| match &point.kind {
        CfgPointKind::Evaluate(ScalarExpression::Unary { operand, .. }) => &**operand as *const _,
        _ => panic!("evaluation expression"),
    };
    let before = operand_pointer(&live[0]);
    reset_contract_replay_points(&mut live, &evaluated);
    assert_eq!(operand_pointer(&live[0]), before);
    assert_eq!(live.as_slice(), &evaluated);

    live[0].id = CfgPointId(2);
    live[0].kind = CfgPointKind::Evaluate(ScalarExpression::Boolean { value: false, span });
    reset_contract_replay_points(&mut live, &evaluated);
    assert_eq!(live.as_slice(), &evaluated);
}

fn transfer_function_output_contracts<'a>(
    result: &mut FunctionReferenceResult,
    previous: &ReferenceOutputContracts<'_>,
    contracts: &'a ReferenceOutputContracts<'_>,
    inputs: &mut HashMap<CfgPointId, &'a [ReferenceOrigin]>,
    replays: &mut Vec<ReferenceContractReplay>,
    cursor: &mut usize,
) {
    for arm in &mut result.arms {
        transfer_function_output_contracts(arm, previous, contracts, inputs, replays, cursor);
    }
    let index = *cursor;
    *cursor += 1;
    let initial = index == replays.len();
    if initial {
        replays.push(ReferenceContractReplay {
            module_calls: result.cfg.initial_points.iter().filter_map(|point| {
                matches!(&point.kind, CfgPointKind::Call {
                    expression: ScalarExpression::Call { .. },
                    target: ResolvedCallTarget::ModuleCallable { .. },
                    ..
                }).then_some(point.id)
            }).collect(),
            ..ReferenceContractReplay::default()
        });
    }
    let replay = &mut replays[index];
    let mut changed = initial;
    inputs.clear();
    result.aggregate.checked_successor_contract = false;
    result.aggregate.raw_read_forward_contract = false;
    for &id in &replay.module_calls {
        let CfgPointKind::Call {
            expression: ScalarExpression::Call { type_arguments, .. },
            output,
            target: ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete },
            ..
        } = &result.cfg.initial_points[id.0].kind else {
            unreachable!("recorded module call point")
        };
        let current = contracts.find(source, *declaration_span, concrete, *output);
        if !changed {
            let prior = previous.find(source, *declaration_span, concrete, *output);
            changed = current.map(|(row, _)| &row.origins) != prior.map(|(row, _)| &row.origins);
        }
        if let Some((row, unique)) = current {
            inputs.insert(id, row.origins.as_slice());
            if *output == 0 && type_arguments.is_empty() && row.independent_static && unique {
                result.aggregate.checked_successor_contract |= result.aggregate.checked_successor_candidate == Some(id);
                result.aggregate.raw_read_forward_contract |= result.aggregate.raw_read_forward_candidate == Some(id)
                    && match concrete {
                        ConcreteCallSelection::Declaration => true,
                        ConcreteCallSelection::Overload(arm) => arm.substitutions.is_empty(),
                    };
            }
        }
    }
    if !result.cfg.initial_points.is_empty() && changed {
        reset_contract_replay_points(&mut result.cfg.points, &result.cfg.initial_points);
        let candidate = match (&result.proof_points.scalar_descriptor_install, &result.proof_points.backing_descriptor_install) {
            (ScalarDescriptorCandidates::One(destination, marker), _) => Some((destination, marker)),
            (ScalarDescriptorCandidates::None, ScalarDescriptorCandidates::One(destination, marker))
                if !result.proof_points.has_nonlexical_install && result.cfg.allocations.is_empty()
                => Some((destination, marker)),
            _ => None,
        };
        let mut descriptor = candidate.and_then(|(_, marker)| {
            let capture = result.cfg.points.get(marker.capture.0)?;
            matches!(&capture.kind, CfgPointKind::CaptureAssignmentPrevious { writes }
                if writes.get(marker.output) == Some(&marker.frozen.install))
                .then_some(ScalarDescriptorReplay { candidate: marker.as_ref(), passive: result.aggregate.passive_descriptor_read.as_deref().filter(|_| marker.validate_backing),
                    invalid: false, exited: false })
        });
        let transferred = transfer_reference_facts(
            (&mut result.cfg).into(),
            &BTreeMap::new(),
            inputs,
            None,
            descriptor.as_mut(),
        );
        #[cfg(test)]
        {
            replay.transfers += 1;
        }
        result.aggregate.checked_producer_authoritative = transferred.is_empty()
            && !result.aggregate.checked_producer_sources.is_empty()
            && result.aggregate.checked_producer_sources.iter().all(|(_, terminal)| {
                use aggregate::CheckedProducerTerminal;
                let valid = |id: CfgPointId, matches: &dyn Fn(&ReferenceOrigin) -> bool| {
                    result.cfg.points[id.0].possible_origins.as_ref().is_some_and(|origins| {
                        origins.len() == 1 && origins.iter().all(|origin| matches(&result.cfg.facts[origin.0]))
                    })
                };
                match terminal {
                    CheckedProducerTerminal::Null(point) => valid(*point, &|origin| matches!(origin, ReferenceOrigin::Null { .. })),
                    CheckedProducerTerminal::Fresh { borrow, descriptor } => {
                        valid(*borrow, &|origin| matches!(origin, ReferenceOrigin::Fresh { loan, allocation }
                            if loan.origin_place.binding == *descriptor && allocation.source == descriptor.source
                                && allocation.function_span == descriptor.function_span))
                    }
                    CheckedProducerTerminal::Unknown => true,
                }
            });
        result.aggregate.checked_backing_forward = result.aggregate.checked_backing_forward_candidate
            .filter(|&(_, primary, terminal)| {
                let Some(origins) = result.cfg.points[primary.0].possible_origins.as_ref() else { return false };
                transferred.is_empty()
                    && result.cfg.points[terminal.0].possible_origins.as_ref() == Some(origins)
                    && origins.iter().any(|id| matches!(&result.cfg.facts[id.0], ReferenceOrigin::Fresh { loan, .. }
                        if matches!(loan.origin_place.binding.kind, ReferenceBindingKind::CallOutput { point, output: 0 } if point == primary)))
                    && origins.iter().all(|id| matches!(&result.cfg.facts[id.0], ReferenceOrigin::Null { .. })
                        || matches!(&result.cfg.facts[id.0], ReferenceOrigin::Fresh { loan, .. }
                            if matches!(loan.origin_place.binding.kind, ReferenceBindingKind::CallOutput { point, output: 0 } if point == primary)))
            }).map(|(ordinal, primary, _)| (ordinal, primary));
        let install = descriptor.filter(|proof| transferred.is_empty() && proof.exited && !proof.invalid)
            .and_then(|proof| candidate.map(|(destination, _)| (*destination, proof.candidate)));
        result.aggregate.scalar_descriptor_assignment = install
            .filter(|(_, marker)| !marker.validate_backing)
            .map(|(destination, marker)| (destination.0, marker.call.0, marker.output));
        result.aggregate.checked_backing_assignment = install
            .filter(|(_, marker)| marker.validate_backing)
            .map(|(destination, marker)| (destination.0, marker.call.0, marker.frozen.rhs));
        replay.errors = transferred;
    }
}

fn resolve_reference_output_contracts(
    modules: &mut [ModuleReferenceView<'_>],
) -> Vec<ReferenceAnalysisError> {
    #[cfg(test)]
    stage_observations::record_output_contracts();
    let mut previous = ReferenceOutputContracts::default();
    let mut contracts = ReferenceOutputContracts::default();
    let mut replays = Vec::new();
    loop {
        let mut inputs = HashMap::new();
        let mut cursor = 0;
        for module in modules.iter_mut() {
            for (_, result) in module.results.iter_mut() {
                transfer_function_output_contracts(
                    result, &previous, &contracts, &mut inputs, &mut replays, &mut cursor,
                );
            }
        }
        drop(inputs);
        let mut next = Vec::new();
        for module in modules.iter_mut() {
            for (index, result) in module.results.iter_mut() {
                let ScalarItem::Function(function) = &module.items[*index] else {
                    unreachable!("function result ordinal")
                };
                collect_function_output_contracts(
                    module.source,
                    result,
                    function.name_span,
                    ReferenceCallableBody::Declaration,
                    &mut next,
                );
            }
        }
        if next == contracts.rows {
            return replays.into_iter().flat_map(|replay| replay.errors).collect();
        }
        previous = std::mem::replace(&mut contracts, ReferenceOutputContracts::new(next));
    }
}

struct ReferenceTemplateIndex<'a> {
    modules: HashMap<
        &'a SourceIdentity,
        HashMap<ByteSpan, (&'a ScalarFunction, &'a FunctionReferenceResult)>,
    >,
}

impl<'a> ReferenceTemplateIndex<'a> {
    fn new(modules: &'a [ModuleReferenceView<'_>]) -> Self {
        let mut index = HashMap::new();
        for module in modules {
            index.entry(module.source).or_insert_with(|| {
                let mut declarations = HashMap::new();
                for (ordinal, result) in module.results.iter() {
                    let ScalarItem::Function(function) = &module.items[*ordinal] else {
                        unreachable!("function result ordinal")
                    };
                    declarations
                        .entry(function.name_span)
                        .or_insert((function, result));
                }
                declarations
            });
        }
        Self { modules: index }
    }
}

struct FunctionPolicyResult {
    policies: Vec<SpecializedCopyPolicy>,
    arms: Vec<FunctionPolicyResult>,
}

impl FunctionPolicyResult {
    fn apply(self, result: &mut FunctionReferenceResult) {
        for (update, arm) in self.arms.into_iter().zip(&mut result.arms) {
            update.apply(arm);
        }
        result.cfg.specialized_policies.extend(self.policies);
    }
}

fn specialize_reference_results(
    modules: &mut [ModuleReferenceView<'_>],
    structs: &[ScalarStruct],
    enums: &[ScalarEnum],
) -> Vec<ReferenceAnalysisError> {
    let templates = ReferenceTemplateIndex::new(modules);
    let mut errors = Vec::new();
    let mut updates = Vec::new();
    for module in modules.iter() {
        #[cfg(test)]
        stage_observations::record_copy_specialization();
        let mut module_updates = Vec::new();
        for (ordinal, result) in module.results.iter() {
            let ScalarItem::Function(function) = &module.items[*ordinal] else {
                unreachable!("function result ordinal")
            };
            let (update, current_errors) = derive_function_specialized_copy_policies(
                function, result, &templates, structs, enums,
            );
            module_updates.push(update);
            errors.extend(current_errors);
        }
        updates.push(module_updates);
    }
    drop(templates);
    for (module, updates) in modules.iter_mut().zip(updates) {
        for ((_, result), update) in module.results.iter_mut().zip(updates) {
            update.apply(result);
        }
    }
    errors
}

fn derive_function_specialized_copy_policies(
    function: &ScalarFunction,
    result: &FunctionReferenceResult,
    templates: &ReferenceTemplateIndex<'_>,
    structs: &[ScalarStruct],
    enums: &[ScalarEnum],
) -> (FunctionPolicyResult, Vec<ReferenceAnalysisError>) {
    let mut errors = Vec::new();
    let mut arms = Vec::new();
    let mut policies = Vec::new();
    for (arm, result) in function.overload_arms.iter().zip(&result.arms) {
        let (update, current_errors) =
            derive_function_specialized_copy_policies(arm, result, templates, structs, enums);
        arms.push(update);
        errors.extend(current_errors);
    }
    let generic_parameters = function
        .generic_parameters
        .iter()
        .map(|parameter| parameter.name.clone())
        .collect::<BTreeSet<_>>();
    for point in &result.cfg.points {
        let CfgPointKind::Call {
            expression: ScalarExpression::Call { type_arguments, .. },
            output: 0,
            target:
                ResolvedCallTarget::ModuleCallable {
                    source,
                    declaration_span,
                    concrete,
                },
            ..
        } = &point.kind
        else {
            continue;
        };
        let error = || ReferenceAnalysisError::MissingContext {
            source_span: point.source_span.clone(),
            reason: ReferenceAnalysisErrorReason::MissingResolvedCallTarget,
        };
        let Some((declaration, declaration_result)) = templates
            .modules
            .get(source)
            .and_then(|module| module.get(declaration_span))
        else {
            errors.push(error());
            continue;
        };
        let template = match concrete {
            ConcreteCallSelection::Overload(selection) => declaration
                .overload_arms
                .get(selection.arm_index)
                .zip(declaration_result.arms.get(selection.arm_index)),
            ConcreteCallSelection::Declaration => Some((*declaration, *declaration_result)),
        };
        let Some((template, template_result)) = template else {
            errors.push(error());
            continue;
        };
        if template.generic_parameters.is_empty() {
            continue;
        }
        let substitutions = match concrete {
            ConcreteCallSelection::Overload(selection) => selection.substitutions.clone(),
            ConcreteCallSelection::Declaration => {
                if type_arguments.len() != template.generic_parameters.len() {
                    errors.push(error());
                    continue;
                }
                template
                    .generic_parameters
                    .iter()
                    .zip(type_arguments)
                    .map(|(parameter, argument)| (parameter.name.clone(), argument.ty.clone()))
                    .collect()
            }
        };
        if template
            .generic_parameters
            .iter()
            .any(|parameter| !substitutions.contains_key(&parameter.name))
        {
            errors.push(error());
            continue;
        }
        let mut deferred = BTreeMap::new();
        for template_point in &template_result.cfg.points {
            let ty = match &template_point.kind {
                CfgPointKind::DeferredMove { ty, .. }
                | CfgPointKind::DeferredMoveThrough { ty, .. }
                | CfgPointKind::DeferredArrayElement { ty, .. } => ty,
                _ => continue,
            };
            let concrete_ty = substitute_type(ty, &substitutions);
            match copy_policy(&concrete_ty, structs, enums, &generic_parameters) {
                Ok(CopyPolicy::Move)
                    if matches!(
                        template_point.kind,
                        CfgPointKind::DeferredArrayElement { .. }
                    ) =>
                {
                    errors.push(ReferenceAnalysisError::MissingContext {
                        source_span: point.source_span.clone(),
                        reason: ReferenceAnalysisErrorReason::MoveFromArrayElement,
                    })
                }
                Ok(policy) => {
                    deferred.insert(template_point.id.0, policy);
                    policies.push(SpecializedCopyPolicy {
                        call_point: point.id,
                        template_source: source.clone(),
                        template_function_span: template.span,
                        template_point: template_point.id,
                        ty: concrete_ty,
                        policy,
                    })
                }
                Err(_) => errors.push(error()),
            }
        }
        if !deferred.is_empty() {
            let template_cfg = &template_result.cfg;
            let mut points = template_cfg.initial_points.clone();
            let mut facts = template_cfg.facts.clone();
            let transferred = transfer_reference_facts(
                ReferenceTransferCfg {
                    initial_points: &template_cfg.initial_points,
                    points: &mut points,
                    facts: &mut facts,
                    allocations: &template_cfg.allocations,
                },
                &deferred,
                &HashMap::new(),
                None,
                None,
            );
            errors.extend(transferred.into_iter().map(|error| {
                ReferenceAnalysisError::MissingContext {
                    source_span: point.source_span.clone(),
                    reason: error.reason(),
                }
            }));
        }
    }
    (FunctionPolicyResult { policies, arms }, errors)
}

struct CheckedContractReturn {
    point: CfgPointId,
    output: usize,
    value_point: CfgPointId,
}

impl CheckedContractReturn {
    fn collect(signature: &ScalarType, points: &[ReferenceFlowPoint]) -> Vec<Self> {
        let ScalarType::Callable { outputs, .. } = signature else {
            return Vec::new();
        };
        if !outputs.outputs.iter().any(|output| matches!(output.ty, ScalarType::CheckedReference { .. })) {
            return Vec::new();
        }
        points.iter().filter_map(|point| {
            let CfgPointKind::ReturnOutput { output, value_point, .. } = point.kind else {
                return None;
            };
            matches!(outputs.outputs[output].ty, ScalarType::CheckedReference { .. }).then_some(Self {
                point: point.id,
                output,
                value_point,
            })
        }).collect()
    }
}

struct FunctionReferenceResult {
    cfg: ScalarReferenceCfg,
    checked_contract_returns: Vec<CheckedContractReturn>,
    proof_points: CallablePointFacts,
    aggregate: aggregate::AggregateFlowResult,
    arms: Vec<FunctionReferenceResult>,
}

impl FunctionReferenceResult {
    fn install(self, function: &mut ScalarFunction) {
        self.install_body(function, 0, None, None);
    }

    fn install_body(self, function: &mut ScalarFunction, item: usize, arm: Option<usize>, mut facts: Option<&mut aggregate::InstalledAggregateFacts>) {
        assert_eq!(self.arms.len(), function.overload_arms.len());
        for (index, (result, arm)) in self.arms.into_iter().zip(&mut function.overload_arms).enumerate() {
            result.install_body(arm, item, Some(index), facts.as_deref_mut());
        }
        function.reference_cfg = self.cfg;
        if let Some(facts) = facts {
            if self.aggregate.has_observations() {
                facts.insert((item, arm), self.aggregate);
            }
        }
    }
}

#[cfg(test)]
pub(super) fn record_function_reference_origins(
    source: &SourceIdentity,
    function: &mut ScalarFunction,
    module_names: &HashSet<String>,
    call_sites: &FunctionCallSites,
    structs: &[ScalarStruct],
    enums: &[ScalarEnum],
) -> Vec<ReferenceAnalysisError> {
    let mut errors = Vec::new();
    let result = derive_function_reference_result(
        source,
        function,
        module_names,
        call_sites,
        structs,
        enums,
        false,
        &mut errors,
    );
    result.install(function);
    errors
}

fn derive_function_reference_result(
    source: &SourceIdentity,
    function: &ScalarFunction,
    module_names: &HashSet<String>,
    call_sites: &FunctionCallSites,
    structs: &[ScalarStruct],
    enums: &[ScalarEnum],
    capture_call_points: bool,
    errors: &mut Vec<ReferenceAnalysisError>,
) -> FunctionReferenceResult {
    let entry_errors = errors.len();
    let mut arms = Vec::new();
    assert_eq!(function.overload_arms.len(), call_sites.arms.len());
    for (arm, calls) in function.overload_arms.iter().zip(&call_sites.arms) {
        arms.push(derive_function_reference_result(
            source,
            arm,
            module_names,
            calls,
            structs,
            enums,
            capture_call_points,
            errors,
        ));
    }
    let mut builder =
        ReferenceFlowBuilder::new(source, function, module_names, call_sites, structs, enums);
    builder.capture_call_points = capture_call_points;
    let (cfg, current_errors, proof_points, aggregate) =
        build_function_reference_cfg(builder, function, errors.len() == entry_errors);
    errors.extend(current_errors);
    FunctionReferenceResult {
        checked_contract_returns: CheckedContractReturn::collect(&function.signature, &cfg.initial_points),
        cfg,
        arms,
        proof_points,
        aggregate,
    }
}

#[cfg(test)]
fn derive_function_reference_cfg(
    source: &SourceIdentity,
    function: &ScalarFunction,
    module_names: &HashSet<String>,
    call_sites: &FunctionCallSites,
    structs: &[ScalarStruct],
    enums: &[ScalarEnum],
    prior_children_succeeded: bool,
) -> (ScalarReferenceCfg, Vec<ReferenceAnalysisError>) {
    let builder =
        ReferenceFlowBuilder::new(source, function, module_names, call_sites, structs, enums);
    let (cfg, errors, _, _) =
        build_function_reference_cfg(builder, function, prior_children_succeeded);
    (cfg, errors)
}

fn build_function_reference_cfg(
    mut builder: ReferenceFlowBuilder<'_>,
    function: &ScalarFunction,
    prior_children_succeeded: bool,
) -> (
    ScalarReferenceCfg,
    Vec<ReferenceAnalysisError>,
    CallablePointFacts,
    aggregate::AggregateFlowResult,
) {
    let mut errors = Vec::new();
    let call_sites = builder.call_sites;
    builder.point(
        CfgPointKind::Entry,
        function.span,
        ReferenceScopeId(0),
        BTreeSet::new(),
    );
    for slot in &call_sites.boundary.parameters {
        builder.names.insert(
            slot.name.clone(),
            ReferenceBindingId {
                source: builder.source.clone(),
                function_span: function.span,
                declaration_span: slot.span,
                block_span: function.body.span,
                kind: ReferenceBindingKind::Declared,
            },
        );
    }
    for slot in &call_sites.boundary.parameters {
        let name = &slot.name;
        let span = &slot.span;
        let ty = &slot.ty;
        if builder.capture_call_points {
            builder
                .proof_points
                .formals
                .insert(slot.ordinal, builder.names[name].clone());
        }
        builder
            .binding_types
            .insert(builder.names[name].clone(), ty.clone());
        if slot.ordinal == 0 && matches!(&call_sites.named_place_roots, NamedPlaceRootFacts::Prepared(_))
            && matches!(&function.signature, ScalarType::Callable { parameters, outputs }
            if aggregate::array_roundtrip_signature(parameters, outputs))
        {
            builder.aggregate_facts.array_formal = Some(builder.names[name].clone());
            builder.aggregate_result.array_neutral = matches!(&function.signature, ScalarType::Callable {
                parameters, outputs
            } if aggregate::neutral_array_signature(parameters, outputs))
                && call_sites.allocation_length_call_targets.is_empty()
                && call_sites.callable_escapes.is_empty()
                && call_sites.structure.module_storage_uses.is_empty();
        }
        if builder.aggregate_facts.array_formal.is_some() && aggregate::array_neutral_scalar(ty) {
            builder.aggregate_facts.neutral_array_scalars.insert(builder.names[name].clone());
        }
        if let ScalarType::Struct(id) = ty {
            builder.aggregate_facts.formals.insert(slot.ordinal, builder.names[name].clone());
            if let Some(declaration) = builder.structs.iter().find(|structure| &structure.id == id) {
                let mut raw = declaration.fields.iter().filter(|field| matches!(field.ty, ScalarType::RawPointer(_)));
                if let (Some(only), None) = (raw.next(), raw.next()) {
                    builder.aggregate_facts.read_fields.insert(slot.ordinal, only.id.clone());
                }
            }
        }
        if matches!(ty, ScalarType::RawPointer(_)) {
            builder.aggregate_facts.raw_formals.insert(slot.ordinal, builder.names[name].clone());
        }
        if let ScalarType::CheckedReference { mutability, .. } = ty {
            let binding = builder.names[name].clone();
            let loan = ReferenceLoanId {
                mode: *mutability,
                origin_place: ReferencePlaceId {
                    source: builder.source.clone(),
                    function_span: function.span,
                    declaration_span: *span,
                    block_span: function.body.span,
                    binding: binding.clone(),
                    projections: Vec::new(),
                    place: ScalarPlace::Name {
                        name: name.clone(),
                        span: *span,
                    },
                },
                creation_span: *span,
                parent: None,
            };
            let id = builder.intern(ReferenceOrigin::BorrowedFrom {
                parameter: slot.ordinal,
                loan,
            });
            builder.checked.insert(binding.clone());
            builder
                .origins
                .insert(binding.clone(), BTreeSet::from([id]));
            builder.point(
                CfgPointKind::Bind { binding },
                *span,
                ReferenceScopeId(0),
                BTreeSet::from([id]),
            );
        }
    }
    if builder.aggregate_facts.formals.len() == 1 && builder.aggregate_facts.raw_formals.is_empty()
        && (aggregate::ordinary_formal_outputs(&call_sites.boundary.root_outputs)
            || builder.independent_checked_query)
    {
        builder.formal_forward_shape = Some((None, None));
    }
    match builder.block(&function.body, call_sites.structure.root) {
        Err(error) => errors.push(error),
        Ok(result) => {
            if matches!(
                call_sites.boundary.results.first(),
                Some(DeclaredResultSlot {
                    ty: ScalarType::CheckedReference { .. },
                    ..
                })
            ) && result.is_none()
                && call_sites.structure.blocks[call_sites.structure.root.0]
                    .final_outputs()
                    .next()
                    .is_some()
            {
                let span = call_sites.structure.blocks[call_sites.structure.root.0]
                    .final_outputs()
                    .next()
                    .expect("root final output")
                    .span;
                errors.push(builder.missing_context(
                    span,
                    ReferenceAnalysisErrorReason::MissingCheckedReferenceOrigin,
                ));
            }
        }
    }
    drop(builder.origin_index);
    let mut aggregate = std::mem::take(&mut builder.aggregate_result);
    if let ScalarDescriptorCandidates::One(_, marker) = &builder.proof_points.backing_descriptor_install {
        aggregate.passive_descriptor_read = passive_descriptor_read(
            &builder.cfg, marker, &builder.aggregate_facts, call_sites,
            &builder.proof_points, builder.structs).map(Box::new);
    }
    if prior_children_succeeded && errors.is_empty() && !builder.cfg.points.is_empty() {
        builder.cfg.initial_points = builder.cfg.points.clone();
        if let Some((Some(moved), Some(call))) = builder.formal_forward_shape {
            let terminal = builder.cfg.points.last().map(|point| &point.kind);
            if matches!(terminal, Some(CfgPointKind::Return))
                || (call_sites.boundary.root_outputs.is_empty()
                    && matches!(terminal, Some(CfgPointKind::ScopeExit)))
            {
                builder.aggregate_facts.formal_forward_shape = Some((moved, call));
            }
        }
        let flow = builder.aggregate_facts.observes_values().then_some((
            &builder.aggregate_facts,
            call_sites,
            &mut aggregate,
        ));
        let provisional = transfer_reference_facts((&mut builder.cfg).into(), &BTreeMap::new(), &HashMap::new(), flow, None);
        if provisional.is_empty() {
            for &(end, _) in &builder.aggregate_facts.checked_producer_arms {
                aggregate.checked_producer_backing.entry(end).or_insert(aggregate::CheckedProducerBacking::Unknown);
            }
            aggregate.checked_producer_sources = std::mem::take(&mut builder.aggregate_facts.checked_producer_arms);
        } else {
            aggregate.checked_producer_backing.clear();
        }
    }
    aggregate.returning_leaf = errors.is_empty() && prior_children_succeeded && builder.returning_leaf_prefix
        && matches!(builder.cfg.points.last().map(|point| &point.kind), Some(CfgPointKind::Return));
    if builder.independent_checked_query {
        aggregate.checked_successor_candidate = aggregate.formal_forward.map(|(_, point, _, _)| point);
        if !builder.cfg.initial_points.is_empty()
            && (!builder.aggregate_facts.raw_formals.is_empty()
                || !builder.aggregate_facts.read_fields.is_empty())
        {
            let returned = builder.cfg.initial_points.iter().rev().find_map(|point| {
                match point.kind {
                    CfgPointKind::ReturnOutput { output: 0, value_point, checked: true } => Some(value_point),
                    _ => None,
                }
            });
            aggregate.raw_read_forward_candidate = returned.filter(|point| {
                matches!(&builder.cfg.initial_points[point.0].kind,
                    CfgPointKind::Call { output: 0, target: ResolvedCallTarget::ModuleCallable { .. }, .. })
            });
        }
    }
    if !errors.is_empty() || !prior_children_succeeded {
        aggregate.array_returns.clear();
        aggregate.array_rebinds.clear();
        aggregate.local_array_failure_arms.clear();
        aggregate.checked_producer_backing.clear();
    }
    aggregate.array_calls = builder.aggregate_facts.array_calls;
    aggregate.checked_result_origins = builder.checked_result_origins;
    aggregate.allocation_slots = builder.aggregate_facts.allocation_slots;
    aggregate.calls = builder.aggregate_facts.calls;
    aggregate.formals = builder.aggregate_facts.formals;
    aggregate.read_formals = builder.aggregate_facts.raw_formals.into_keys().collect();
    aggregate.read_formal_fields = builder.aggregate_facts.read_fields;
    (builder.cfg, errors, builder.proof_points, aggregate)
}


#[cfg(feature = "internal-checker")]
fn is_candidate_retained_finite_float_narrow(root:&ScalarExpression,is_float:impl Fn(&str)->bool)->bool {
    use super::UnaryOperator;
    // Preserve the real operands of a call-free float Narrow. Other
    // expressions keep their original specialized or conservative routes.
    let mut pending=vec![root];
    while let Some(node)=pending.pop() {
        match node {
            ScalarExpression::Boolean {..}=>{}
            ScalarExpression::Unary {operator:UnaryOperator::LogicalNot,operand,..}=>pending.push(operand),
            ScalarExpression::Binary {operator:BinaryOperator::And|BinaryOperator::Or,left,right,..}=>
                pending.extend([left.as_ref(),right.as_ref()]),
            ScalarExpression::Binary {operator,left,right,..}
                if super::symbolic_integer::IntegerRelation::from_operator(operator).is_some()=>{
                for mut operand in [left.as_ref(),right.as_ref()] {
                    loop {
                        match operand {
                            ScalarExpression::Unary {operator:UnaryOperator::Negate,operand:child,..}=>operand=child,
                            ScalarExpression::Float {..}=>break,
                            ScalarExpression::Name {name,..} if is_float(name)=>break,
                            _=>return false,
                        }
                    }
                }
            }
            _=>return false,
        }
    }
    true
}

#[cfg(feature = "internal-checker")]
fn is_candidate_retained_requirement_predicate(root:&ScalarExpression,
    mut scalar_tree: bool, name_lanes: impl Fn(&str)->(bool,bool)) -> bool {
    // Retain the call-free scalar tree for the range engine, or the
    // existing storage-aware shapes for the consuming VM. This is only
    // an occurrence-retention sieve; neither receives authority from it.
    let mut uses_storage=false;
    let mut uses_float_local=false;
    let mut calls=false;
    let mut pending=vec![root];
    while let Some(node)=pending.pop() {
        match node {
            ScalarExpression::Boolean {..}|ScalarExpression::Integer {..}=>{}
            ScalarExpression::Float {..}=>scalar_tree=false,
            ScalarExpression::Name {name,..}=>{
                let (module,float_local)=name_lanes(name);
                uses_storage|=module;
                uses_float_local|=float_local;
            }
            ScalarExpression::Binary {operator,left,right,..} if matches!(operator,
                BinaryOperator::And|BinaryOperator::Or|BinaryOperator::Equal|BinaryOperator::NotEqual
                |BinaryOperator::Less|BinaryOperator::LessEqual|BinaryOperator::Greater|BinaryOperator::GreaterEqual
                |BinaryOperator::Add|BinaryOperator::Subtract|BinaryOperator::Multiply|BinaryOperator::Divide|BinaryOperator::Remainder)=>
                pending.extend([right.as_ref(),left.as_ref()]),
            ScalarExpression::Unary {operator,operand,..} if matches!(operator,super::UnaryOperator::LogicalNot|super::UnaryOperator::Negate)=>
                pending.push(operand),
            ScalarExpression::If {condition,then_branch,else_branch,..}=>{
                pending.push(condition);
                for block in [then_branch,else_branch] {
                    if block.unsafe_context || block.final_output_values.len()!=1 { return false; }
                    let Some((_,prefix))=block.items.split_last() else { return false; };
                    for item in prefix {
                        let super::ScalarBlockItem::LocalBinding(binding)=item else { return false; };
                        if binding.is_allocation || binding.receivers.len()!=1 || binding.contextual_storage().is_some() { return false; }
                        pending.push(&binding.value);
                    }
                    let Some((value,_))=block.final_expressions().next() else { return false; };
                    pending.push(value);
                }
            }
            ScalarExpression::Call {receiver:None,arguments,..}=>{
                calls=true;
                scalar_tree=false;
                pending.extend(arguments.iter());
            }
            ScalarExpression::IndexedRead {place,..}=>{
                scalar_tree=false;
                let mut cursor=place;
                while let super::ScalarPlace::Index {base,index,..}=cursor {
                    if !matches!(index.as_ref(),ScalarExpression::Integer {..}|ScalarExpression::Name {..}) { return false; }
                    uses_storage=true;
                    cursor=base.as_ref();
                }
                if !matches!(cursor,super::ScalarPlace::Name {..}) { return false; }
            }
            _=>return false,
        }
    }
    // A resolved finite float may supply an exact projected operand. Keep only
    // its call-free tree; actual type, order and values remain obligations
    // of the provider, not facts established by this retention sieve.
    // Direct scalar calls in a predicate also need their original operand
    // occurrences. Retention is not permission to evaluate them: call target,
    // arguments, purity, and result are still checked by the consumer.
    uses_storage || scalar_tree || calls || uses_float_local
}
