//! Translate prepared execution points into the origin dataflow vocabulary.
//! This module does not validate the language or issue a Build verdict.

use super::ownership_conflicts::{refine_conflicts, resolved_loan_place, PotentialAccessConflict,
    PotentialBorrowConflict, Probe};
use super::ownership_index::IndexResolutions;
use super::ownership_origins::{Assignment, Candidate, Edge, Graph, Issuance, Loan, Origin, OriginVerdict, Origins, Point, PrecisionStats};
use super::ownership_prepare::{self, AccessIntent, AccessOccurrence, CallOccurrence, IndexComparison, IndexRelation, MissingPlaceFact, PlaceRoot, PreparedPlace, ResourceIntent, ValueTransport};
use super::{
    ScalarReferenceMutability, SemanticBindingStep, SemanticCaptureFact,
    SemanticConstant, SemanticExecutionAddress, SemanticFact, SemanticLocalSlot,
    SemanticFlow, SemanticFlowGuard, SemanticFlowPoint, SemanticNode, SemanticOperation, SemanticQuery, SemanticQuerySession,
    SemanticStorageFact, SemanticType,
};
use super::ownership_specialization::Context;
use super::ownership_transport::{binding_value, move_candidates, moved_accesses, transfer_uses, MoveCandidate, PossibleMovedUse};
pub(super) use super::ownership_transport::{TransferTarget, TransferUse};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) enum OriginKey {
    Slot(SemanticStorageFact),
    Value { occurrence: usize, output: usize },
    Subplace(super::ownership_subplaces::Path),
}

#[derive(Debug)]
pub(super) struct BorrowSite {
    pub(super) loan: Loan,
    pub(super) creation: Point,
    pub(super) mode: ScalarReferenceMutability,
    pub(super) place: PreparedPlace,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum IncomingSource {
    Parameter { position: usize, ty: SemanticType },
    ProjectedParameter(super::ownership_subplaces::ProjectedInput),
    Capture(SemanticCaptureFact),
    Module { storage: SemanticStorageFact, ty: SemanticType },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct IncomingLoan {
    pub(super) loan: Loan,
    pub(super) origin: Origin,
    pub(super) source: IncomingSource,
}

/// A returned-reference port of the actually selected invocation. This
/// does not allocate or release anything and provides no authority until
/// the callee's contract has been substituted in the caller context.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CallLoan {
    pub(super) loan: Loan,
    pub(super) output: usize,
    pub(super) invocation: usize,
    pub(super) projection: Option<Vec<super::ownership_subplaces::Segment>>,
    pub(super) mode: Option<ScalarReferenceMutability>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct DeferredInvocation {
    pub(super) invocation: CallOccurrence,
    pub(super) point: Point,
    pub(super) arguments: BTreeMap<usize, Origin>,
}

/// These rows describe local flow. Interprocedural effects and memory
/// materialization remain separate inputs, not guessed from a local shape.
pub(super) struct LocalOriginFacts {
    pub(super) formal_types: Vec<SemanticType>,
    pub(super) root: SemanticExecutionAddress,
    pub(super) context: Context,
    pub(super) resource_anchors: std::sync::OnceLock<super::ownership_analysis::ResourcePorts>,
    pub(super) origin_anchors: std::sync::OnceLock<BTreeMap<Loan, super::ownership_analysis::OriginPort>>,
    pub(super) graph: Graph,
    pub(super) keys: HashMap<OriginKey, Origin>,
    pub(super) authored_null_values: HashSet<(Point, Origin)>,
    // A committed whole-local assignment whose sole RHS is the actual null
    // expression. This is not a predicate for interpreting copies or kills.
    direct_null_installs: HashSet<(Point, Origin)>,
    pub(super) points: HashMap<SemanticFlowPoint, Point>,
    pub(super) point_anchors: Vec<SemanticFlowPoint>,
    pub(super) edge_guards: Vec<SemanticFlowGuard>,
    pub(super) allocation_address_guards: HashMap<usize, (SemanticStorageFact, bool)>,
    pub(super) topology: std::sync::OnceLock<super::ownership_resources::Topology>,
    pub(super) sites: Vec<BorrowSite>,
    pub(super) places: Vec<AccessOccurrence>,
    /// Only multi-destination groups need a joint distinctness proof.
    /// The destination owners/operands were already prepared and are
    /// moved here, not reconstructed by re-reading source.
    pub(super) assignment_destinations: Vec<(SemanticFlowPoint, Vec<PreparedPlace>)>,
    pub(super) incoming_loans: Vec<IncomingLoan>,
    pub(super) call_loans: Vec<CallLoan>,
    pub(super) index_ports: Vec<(usize, Loan)>,
    pub(super) calls: Vec<DeferredInvocation>,
    pub(super) projected_call_outputs: Vec<super::ownership_subplaces::ProjectedOutput>,
    pub(super) projected_formal_inputs: Vec<super::ownership_subplaces::ProjectedInput>,
    pub(super) checked_returns: Vec<(usize, Point, Origin)>,
    pub(super) projected_returns: Vec<(ProjectedReturnDemand, Point, Origin)>,
    pub(super) projected_arguments: Vec<(ProjectedArgumentDemand, Point, Origin)>,
    pub(super) resource_observations: Vec<ResourceObservation>,
    pub(super) region_releases: Vec<ownership_prepare::AllocatorSelection>,
    pub(super) completion: Point,
    pub(super) terminal: Option<Point>,
    pub(super) bindings: Vec<BindingSite>,
    pub(super) qualified_fields: Vec<QualifiedFieldSite>,
    pub(super) qualified_field_routes: Vec<super::ownership_subplaces::QualifiedFieldRoute>,
    pub(super) value_sources: Vec<ValueTransport>,
    pub(super) local_value_results: Vec<usize>,
    pub(super) value_joins: Vec<super::ownership_subplaces::ValueJoin>,
    pub(super) dynamic_references: Vec<super::ownership_subplaces::DynamicDemand>,
    pub(super) dynamic_writes: Vec<super::ownership_subplaces::DynamicWrite>,
    pub(super) descriptor_subplaces: super::ownership_subplaces::DescriptorSubplaces,
    pub(super) transfers: Vec<TransferUse>,
    pub(super) old_value_backing_moves: Vec<super::ownership_transport::OldValueBackingMove>,
    pub(super) old_value_discards: Vec<super::ownership_transport::OldValueDiscard>,
    pub(super) closures: Vec<ClosureConnection>,
}

/// A closure's descriptor designates actual lexical cells, not values
/// frozen at this point. They are observed by invocation/escape analysis
/// at the relevant use, rather than prolonging a stale loan at creation.
pub(super) struct ClosureConnection {
    pub(super) at: Point,
    pub(super) construction: ownership_prepare::ClosureConstruction,
}

/// A literal field's own qualifier; the outer binding's qualifier does
/// not flow into this destination or into any expression evaluating it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct QualifiedFieldSite {
    pub(super) at: Point,
    pub(super) field: super::SemanticProjection,
    pub(super) allocator: ownership_prepare::AllocatorSelection,
}

/// A destination's guarded creation and lexical exit expressed in the
/// same edge index as the loan graph. A binding is not an allocated owner
/// until the placement decision supplies that proof.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BindingSite {
    pub(super) storage: SemanticStorageFact,
    pub(super) ty: SemanticType,
    pub(super) position: usize,
    pub(super) install: Point,
    pub(super) success_edge: Option<usize>,
    pub(super) failure_edge: Option<usize>,
    pub(super) lexical_exit: Option<Point>,
    pub(super) allocator: Option<ownership_prepare::AllocatorSelection>,
    pub(super) initializes_value: bool,
    pub(super) initializer_construction: Option<Point>,
}

fn lower_binding_sites(
    access: &ownership_prepare::PreparedAccesses,
    points: &HashMap<SemanticFlowPoint, Point>,
) -> Result<Vec<BindingSite>, LoweringError> {
    let mut index = HashMap::new();
    for (ordinal, edge) in access.flow.edges.iter().enumerate() {
        if let SemanticFlowGuard::Materialized { success } = edge.guard {
            if index.insert((edge.from, success), (ordinal, edge.to)).is_some() {
                return Err(LoweringError::InvalidPoint);
            }
        }
    }
    let find = |edge: super::SemanticFlowEdge, success| index.get(&(edge.from, success))
        .filter(|(_, destination)| *destination == edge.to)
        .map(|(ordinal, _)| *ordinal).ok_or(LoweringError::InvalidPoint);
    access.binding_windows()?.into_iter().map(|site| {
        let install = points.get(&site.install).copied().ok_or(LoweringError::InvalidPoint)?;
        let lexical_exit = site.scope_exit.map(|point|
            points.get(&point).copied().ok_or(LoweringError::InvalidPoint)).transpose()?;
        let (success_edge, failure_edge) = match site.attempt {
            Some(attempt) => (
                Some(find(attempt.success, true)?),
                Some(find(attempt.failure, false)?),
            ),
            None => (None, None),
        };
        let initializer_construction = binding_value(site.initialization, site.receiver.position)?
            .filter(|(ordinal, output)| *output == 0 && access.constructed_structs.contains(ordinal))
            .and_then(|(ordinal, _)| points.get(&SemanticFlowPoint::Execute(SemanticNode::Expression(ordinal))).copied());
        Ok(BindingSite {
            initializer_construction,
            storage: site.receiver.storage.clone(), ty: site.receiver.ty.clone(),
            position: site.receiver.position, install, success_edge, failure_edge, lexical_exit,
            allocator: site.allocator.cloned(),
            initializes_value: !matches!(site.initialization, SemanticBindingStep::Uninitialized),
        })
    }).collect()
}

/// A resource transition observed at an actual call; an origin is an
/// unresolved value until resource identity and loan authority are joined.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ResourceObservation {
    pub(super) intent: ResourceIntent,
    pub(super) point: Point,
    pub(super) checked_origin: Option<Origin>,
    pub(super) region_selection: Option<usize>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum LoweringError {
    Prepare(MissingPlaceFact),
    InvalidPoint,
    UnsupportedReferenceTransport,
}

impl From<MissingPlaceFact> for LoweringError {
    fn from(value: MissingPlaceFact) -> Self { Self::Prepare(value) }
}

#[derive(Default)]
struct PointEffects {
    assignments: Vec<Assignment>,
    issues: Vec<Issuance>,
}

#[derive(Default)]
struct LocalLowering {
    keys: HashMap<OriginKey, Origin>,
    effects: HashMap<SemanticFlowPoint, PointEffects>,
    edge_copies: BTreeMap<usize, Vec<Assignment>>,
    uses: HashSet<(SemanticFlowPoint, Origin)>,
    unresolved: HashSet<OriginKey>,
    authored_null_values: HashSet<(SemanticFlowPoint, Origin)>,
}

impl LocalLowering {
    fn origin(&mut self, key: OriginKey) -> Origin {
        let next = Origin(self.keys.len());
        *self.keys.entry(key).or_insert(next)
    }

    fn value(&mut self, occurrence: usize, output: usize) -> Origin {
        self.origin(OriginKey::Value { occurrence, output })
    }

    fn assignment(
        &mut self,
        point: SemanticFlowPoint,
        destination: OriginKey,
        sources: Vec<Origin>,
    ) -> Result<(), LoweringError> {
        let destination = self.origin(destination);
        let effects = self.effects.entry(point).or_default();
        if effects.assignments.iter().any(|row| row.destination == destination) {
            return Err(LoweringError::UnsupportedReferenceTransport);
        }
        effects.assignments.push(Assignment { destination, sources });
        Ok(())
    }
}

fn merge_reference_output(
    rows: &[&super::ownership_subplaces::ValueJoin],
    lower: &mut LocalLowering,
    ordinal: usize,
) -> Result<(), LoweringError> {
    let destination = lower.value(ordinal, 0);
    let mut contributed = false;
    for row in rows.iter().filter(|row| row.output == 0) {
        let source = lower.value(row.producer, row.projection);
        lower.edge_copies.entry(row.edge).or_default().push(Assignment { destination, sources: vec![source] });
        contributed = true;
    }
    if !contributed {
        return Err(LoweringError::UnsupportedReferenceTransport);
    }
    Ok(())
}

fn retain_return_origins(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    flow: &SemanticFlow,
    declared: &[SemanticType],
    lower: &mut LocalLowering,
) -> Result<Vec<(usize, SemanticFlowPoint, Origin)>, LoweringError> {
    let SemanticFlowPoint::Leave(SemanticNode::Block(block)) = flow.completion else {
        return Err(LoweringError::InvalidPoint);
    };
    let SemanticFact::PublishedOutputs(outputs) = ownership_prepare::read(session,
        SemanticQuery::PublishedOutputs { root: root.clone(), block },
    )? else {
        return Err(LoweringError::InvalidPoint);
    };
    // Named and lexical callables sealed the types of their result lanes
    // during Prepare. A joined closure result or a nonzero call output
    // does not need to be typed again from whichever producer is visible.
    let is_callable = !matches!(root, SemanticExecutionAddress::ModuleInitialization(_));
    let mut retained = Vec::new();
    for output in outputs {
        let SemanticNode::Expression(ordinal) = output.producer else {
            return Err(LoweringError::InvalidPoint);
        };
        let ty = if is_callable {
            declared.get(output.position).cloned().ok_or(LoweringError::InvalidPoint)?
        } else if output.projection == 0 {
            ownership_prepare::operation(session, root, ordinal)?.1
        } else {
            let SemanticFact::Invocation(call) = ownership_prepare::read(session,
                SemanticQuery::Invocation { root: root.clone(), ordinal },
            )? else {
                return Err(LoweringError::UnsupportedReferenceTransport);
            };
            call.signature.outputs.get(output.projection).cloned().ok_or(LoweringError::InvalidPoint)?
        };
        if matches!(ty, SemanticType::CheckedReference { .. }) {
            let origin = lower.value(ordinal, output.projection);
            lower.uses.insert((flow.completion, origin));
            retained.push((output.position, flow.completion, origin));
        }
    }
    Ok(retained)
}

pub(super) fn lower_local_origins(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
) -> Result<LocalOriginFacts, LoweringError> {
    lower_origins_in_context(session, root, None)
}

pub(super) fn lower_origins_in_context(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    instance: Option<&super::SemanticInstanceId>,
) -> Result<LocalOriginFacts, LoweringError> {
    lower_origins_with_demand(session, root, instance, &[], &[], &IndexResolutions::default())
}

/// A concrete caller asks only for the leaves it actually consumes.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct ProjectedReturnDemand {
    pub(super) output: usize,
    pub(super) suffix: Vec<super::ownership_subplaces::Segment>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct ProjectedArgumentDemand {
    pub(super) invocation: usize,
    pub(super) position: usize,
    pub(super) suffix: Vec<super::ownership_subplaces::Segment>,
}

pub(super) fn lower_origins_with_demand(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    instance: Option<&super::SemanticInstanceId>,
    projected_outputs: &[ProjectedReturnDemand],
    projected_inputs: &[ProjectedArgumentDemand],
    resolutions: &IndexResolutions,
) -> Result<LocalOriginFacts, LoweringError> {
    use SemanticFlowPoint as Flow;
    let context = Context::validated(root, instance)?;
    let SemanticFact::ExecutionSignature(signature) = ownership_prepare::read(
        session, SemanticQuery::ExecutionSignature(root.clone()),
    )? else { return Err(LoweringError::InvalidPoint); };
    let mut formal_types = signature.inputs;
    let mut declared_outputs = signature.outputs;
    for ty in formal_types.iter_mut().chain(&mut declared_outputs) {
        context.instantiate(ty)?;
    }
    let mut access = ownership_prepare::place_accesses(session, root)?;
    context.accesses(session, &mut access)?;
    resolutions.apply(&mut access);
    let mut points = HashMap::new();
    let mut ordered_points = Vec::new();
    for point in [access.flow.entry, access.flow.completion].into_iter()
        .chain(access.flow.edges.iter().flat_map(|edge| [edge.from, edge.to]))
    {
        points.entry(point).or_insert_with(|| {
            let next = Point(ordered_points.len());
            ordered_points.push(point);
            next
        });
    }

    let mut lower = LocalLowering::default();
    let mut sites = Vec::new();
    for row in &access.places {
        let parent = match row.place.root {
            PlaceRoot::CheckedReference { value: SemanticNode::Expression(ordinal), .. } =>
                Some(lower.value(ordinal, 0)),
            PlaceRoot::CheckedReference { .. } => return Err(LoweringError::InvalidPoint),
            _ => None,
        };
        if let Some(parent) = parent {
            lower.uses.insert((row.point, parent));
        }
        if let AccessIntent::Borrow(mode) = row.intent {
            let Flow::Execute(SemanticNode::Expression(occurrence)) = row.point else {
                return Err(LoweringError::InvalidPoint);
            };
            let loan = Loan(sites.len());
            let destination = OriginKey::Value { occurrence, output: 0 };
            let origin = lower.origin(destination.clone());
            lower.assignment(row.point, destination, parent.into_iter().collect())?;
            lower.effects.entry(row.point).or_default().issues.push(Issuance { origin, loan });
            sites.push(BorrowSite { loan, creation: points[&row.point], mode, place: row.place.clone() });
        }
    }

    let mut call_loans = Vec::new();
    let mut calls = Vec::new();
    for call in &access.calls {
        let Flow::Execute(SemanticNode::Expression(occurrence)) = call.execution else {
            return Err(LoweringError::InvalidPoint);
        };
        let invocation = calls.len();
        let mut arguments = BTreeMap::new();
        for &(position, operand) in &call.arguments {
            let Some(ty) = call.call.signature.inputs.get(position) else {
                return Err(LoweringError::InvalidPoint);
            };
            if !matches!(ty, SemanticType::CheckedReference { .. }) {
                continue;
            }
            let SemanticNode::Expression(argument) = operand else {
                return Err(LoweringError::InvalidPoint);
            };
            let origin = lower.value(argument, 0);
            arguments.insert(position, origin);
            lower.uses.insert((call.execution, origin));
        }
        calls.push(DeferredInvocation { invocation: call.clone(), point: points[&call.execution], arguments });
        // Represent the selected call's checked outputs as unresolved ports,
        // not local issuances that would authorize a use or an escape.
        for (output, ty) in call.call.signature.outputs.iter().enumerate() {
            let SemanticType::CheckedReference { mutability, .. } = ty else { continue; };
            let loan = Loan(sites.len() + call_loans.len());
            let key = OriginKey::Value { occurrence, output };
            let origin = lower.origin(key.clone());
            lower.assignment(call.execution, key, vec![])?;
            lower.effects.entry(call.execution).or_default().issues.push(Issuance { origin, loan });
            call_loans.push(CallLoan { loan, output, invocation, projection: None, mode: Some(*mutability) });
        }
    }

    let transports = transfer_uses(session, root, &access, &points)?;
    let old_value_backing_moves = super::ownership_transport::retained_owner_snapshots(session, &access, &transports, &points);
    let old_value_discards = super::ownership_transport::discarded_owner_snapshots(session, &access, &transports, &points);
    let completes = access.flow.entry == access.flow.completion
        || access.flow.edges.iter().any(|edge| edge.to == access.flow.completion);
    let projected_returns = if projected_outputs.is_empty() || !completes {
        Vec::new()
    } else {
        let Flow::Leave(SemanticNode::Block(block)) = access.flow.completion else {
            return Err(LoweringError::InvalidPoint);
        };
        let SemanticFact::PublishedOutputs(outputs) = ownership_prepare::read(session,
            SemanticQuery::PublishedOutputs { root: root.clone(), block })? else {
            return Err(LoweringError::InvalidPoint);
        };
        projected_outputs.iter().map(|demand| {
            if demand.suffix.is_empty() {
                return Err(LoweringError::InvalidPoint);
            }
            let Some(producer) = outputs.iter().find(|row| row.position == demand.output) else {
                return Err(LoweringError::UnsupportedReferenceTransport);
            };
            let SemanticNode::Expression(occurrence) = producer.producer else {
                return Err(LoweringError::InvalidPoint);
            };
            let path = super::ownership_subplaces::Path::selected_output(
                occurrence, producer.projection, &demand.suffix,
            );
            Ok((demand.clone(), path))
        }).collect::<Result<Vec<_>, _>>()?
    };
    let projected_arguments = projected_inputs.iter().map(|demand| {
        let call = calls.get(demand.invocation).ok_or(LoweringError::InvalidPoint)?;
        let Some((_, SemanticNode::Expression(occurrence))) = call.invocation.arguments.iter()
            .find(|(position, _)| *position == demand.position) else {
            return Err(LoweringError::UnsupportedReferenceTransport);
        };
        if demand.suffix.is_empty() {
            return Err(LoweringError::InvalidPoint);
        }
        let path = super::ownership_subplaces::Path::selected_output(*occurrence, 0, &demand.suffix);
        Ok((demand.clone(), call.invocation.execution, path))
    }).collect::<Result<Vec<_>, _>>()?;
    let demand = projected_returns.iter().map(|(_, path)| path.clone())
        .chain(projected_arguments.iter().map(|(_, _, path)| path.clone()));
    let value_joins = super::ownership_subplaces::collect_value_joins(session, root, &access, &ordered_points)?;
    let mut joining = HashMap::<_, Vec<_>>::new();
    for row in &value_joins {
        joining.entry(row.occurrence).or_default().push(row);
    }
    let subplaces = super::ownership_subplaces::plan(session, root, &access, &transports, &context,
        &ordered_points, &value_joins, &points, demand)?;
    for (timing, destination, source) in subplaces.transfers {
        use super::ownership_subplaces::Timing;
        let value = lower.origin(source);
        match timing {
            Timing::Point(point) => lower.assignment(point, destination, vec![value])?,
            Timing::Edge(index) => {
                let destination = lower.origin(destination);
                let rows = lower.edge_copies.entry(index).or_default();
                if rows.iter().any(|row| row.destination == destination) {
                    return Err(LoweringError::UnsupportedReferenceTransport);
                }
                rows.push(Assignment { destination, sources: vec![value] });
            }
        }
    }
    lower.unresolved.extend(subplaces.missing);
    let descriptor_subplaces = subplaces.descriptors;
    let dynamic_references = subplaces.dynamic_references;
    let dynamic_writes = subplaces.dynamic_writes;
    let projected_call_outputs = subplaces.call_outputs;
    for port in &projected_call_outputs {
        let at = calls[port.invocation].invocation.execution;
        let origin = lower.origin(port.origin.clone());
        lower.assignment(at, port.origin.clone(), Vec::new())?;
        let loan = Loan(sites.len() + call_loans.len());
        lower.effects.entry(at).or_default().issues.push(Issuance { origin, loan });
        let output_type = calls[port.invocation].invocation.call.signature.outputs.get(port.output)
            .ok_or(LoweringError::InvalidPoint)?;
        let mode = match super::ownership_subplaces::projected_checked_type(session, &context, output_type.clone(), &port.suffix) {
            Some(SemanticType::CheckedReference { mutability, .. }) => Some(mutability),
            _ => None,
        };
        call_loans.push(CallLoan { loan, output: port.output, invocation: port.invocation,
            projection: Some(port.suffix.clone()), mode });
    }
    let mut index_ports = Vec::new();
    let dynamic_reads = dynamic_references.iter().map(|row| row.occurrence).collect::<HashSet<_>>();
    for demand in &dynamic_references {
        let key = OriginKey::Value { occurrence: demand.occurrence, output: 0 };
        let origin = lower.origin(key.clone());
        // This is an abstract unknown incoming value, not an empty
        // reference or a successful local borrow at the selected path.
        lower.assignment(demand.at, key, Vec::new())?;
        let loan = Loan(sites.len() + call_loans.len() + index_ports.len());
        lower.effects.entry(demand.at).or_default().issues.push(Issuance { origin, loan });
        index_ports.push((demand.occurrence, loan));
    }
    let projected_formal_inputs = subplaces.formal_inputs;
    let mut incoming_loans = BTreeMap::new();
    for port in &projected_formal_inputs {
        let origin = lower.origin(port.origin.clone());
        let loan = Loan(sites.len() + call_loans.len() + index_ports.len() + incoming_loans.len());
        incoming_loans.insert(origin, IncomingLoan { loan, origin,
            source: IncomingSource::ProjectedParameter(port.clone()) });
    }
    for &point in &ordered_points {
        let Flow::Execute(SemanticNode::Expression(ordinal)) = point else { continue; };
        let (tag, mut ty, _) = ownership_prepare::operation(session, root, ordinal)?;
        context.instantiate(&mut ty)?;
        if !matches!(ty, SemanticType::CheckedReference { .. }) {
            continue;
        }
        let destination = OriginKey::Value { occurrence: ordinal, output: 0 };
        if dynamic_reads.contains(&ordinal) { continue; }
        if let Some(source) = subplaces.reads.get(&ordinal) {
            let source = lower.origin(source.clone());
            lower.uses.insert((point, source));
            lower.assignment(point, destination, vec![source])?;
            continue;
        }
        match tag {
            SemanticOperation::CheckedAddress(_) | SemanticOperation::InvokeName | SemanticOperation::InvokePlace => (),
            SemanticOperation::SelectValue | SemanticOperation::Block | SemanticOperation::Match =>
                merge_reference_output(joining.get(&ordinal).map(Vec::as_slice).unwrap_or_default(), &mut lower, ordinal)?,
            SemanticOperation::ReadName | SemanticOperation::ReadMember => {
                if tag == SemanticOperation::ReadMember && matches!(
                    ownership_prepare::projected_member(session, root, ordinal)?,
                    Some(super::SemanticProjection::Field { .. })
                ) {
                    lower.unresolved.insert(destination);
                    continue;
                }
                let storage = ownership_prepare::read(session, SemanticQuery::Storage {
                    root: root.clone(), ordinal,
                })?;
                let SemanticFact::Storage(storage) = storage else { return Err(LoweringError::InvalidPoint); };
                if storage == SemanticStorageFact::Null {
                    let null_value = lower.value(ordinal, 0);
                    lower.authored_null_values.insert((point, null_value));
                    lower.assignment(point, destination, Vec::new())?;
                } else {
                    let source = lower.origin(OriginKey::Slot(storage.clone()));
                    if !incoming_loans.contains_key(&source) {
                        let external = match storage {
                            SemanticStorageFact::Local(SemanticLocalSlot::Parameter { position }) =>
                                Some(IncomingSource::Parameter { position, ty }),
                            SemanticStorageFact::Capture { slot } => {
                                let result = ownership_prepare::read(session,
                                    SemanticQuery::Capture { root: root.clone(), slot })?;
                                let SemanticFact::Capture(mut capture) = result else {
                                    return Err(LoweringError::InvalidPoint);
                                };
                                context.instantiate(&mut capture.ty)?;
                                Some(IncomingSource::Capture(capture))
                            }
                            SemanticStorageFact::Module(_) => Some(IncomingSource::Module { storage, ty }),
                            _ => None,
                        };
                        if let Some(provenance) = external {
                            let loan = Loan(sites.len() + call_loans.len() + index_ports.len() + incoming_loans.len());
                            incoming_loans.insert(source, IncomingLoan { loan, origin: source, source: provenance });
                        }
                    }
                    lower.uses.insert((point, source));
                    lower.assignment(point, destination, vec![source])?;
                }
            }
            // The expression's checked results are its saved previous
            // destinations, installed by the staged group below.
            SemanticOperation::Assign(_) => {}
            // Do not equate an unmodeled producer with the empty origin.
            _ => { lower.unresolved.insert(destination); }
        }
    }

    for (point, binding) in &access.bindings {
        for receiver in &binding.receivers {
            if !matches!(receiver.ty, SemanticType::CheckedReference { .. }) {
                continue;
            }
            let Some(source) = binding_value(&binding.initialization, receiver.position)? else {
                return Err(LoweringError::UnsupportedReferenceTransport);
            };
            let value = lower.value(source.0, source.1);
            lower.assignment(*point, OriginKey::Slot(receiver.storage.clone()), vec![value])?;
        }
    }

    let mut direct_null_installs = HashSet::new();
    let mut install_reference = |lower: &mut LocalLowering, at, slot: OriginKey, producer, output, single: bool| {
        let value = lower.value(producer, output);
        if single && matches!(&slot, OriginKey::Slot(SemanticStorageFact::Local(_)))
            && lower.authored_null_values.contains(&(Flow::Execute(SemanticNode::Expression(producer)), value))
        {
            direct_null_installs.insert((points[&at], lower.origin(slot.clone())));
        }
        lower.assignment(at, slot, vec![value])
    };
    for group in &access.block_assignments {
        if group.evaluations.outputs.len() != group.destinations.len() {
            return Err(LoweringError::InvalidPoint);
        }
        for (&(occurrence, output), place) in group.evaluations.outputs.iter().zip(&group.destinations) {
            if !matches!(place.ty, SemanticType::CheckedReference { .. }) {
                continue;
            }
            if group.evaluations.compound.is_some() {
                return Err(LoweringError::UnsupportedReferenceTransport);
            }
            let Some(path) = super::ownership_subplaces::place_path(place) else {
                return Err(LoweringError::UnsupportedReferenceTransport);
            };
            if !place.steps.is_empty() {
                // The writes of actually demanded subpaths were built above,
                // including complete snapshots across aggregate replacements.
                continue;
            }
            install_reference(&mut lower, group.install, path.origin(), occurrence, output, group.destinations.len() == 1)?;
        }
    }

    for group in &access.expression_assignments {
        for (output, (place, &(producer, projection))) in group.destinations.iter()
            .zip(&group.replacements).enumerate()
        {
            if !matches!(place.ty, SemanticType::CheckedReference { .. }) {
                continue;
            }
            let Some(path) = super::ownership_subplaces::place_path(place) else {
                return Err(LoweringError::UnsupportedReferenceTransport);
            };
            if group.compound.is_some() {
                return Err(LoweringError::UnsupportedReferenceTransport);
            }
            let slot = path.origin();
            let previous = lower.origin(slot.clone());
            lower.uses.insert((group.previous, previous));
            lower.assignment(group.previous, OriginKey::Value { occurrence: group.occurrence, output },
                vec![previous])?;
            if place.steps.is_empty() {
                install_reference(&mut lower, group.install, slot, producer, projection, group.destinations.len() == 1)?;
            }
        }
    }

    // A parameter captured by a closure need not be read by the
    // enclosing body itself. Seed that real entry definition instead
    // of mistaking absence of a local ReadName for absence of a loan.
    for cell in access.closures.iter().flat_map(|closure| &closure.cells) {
        if cell.owner != *root || !matches!(cell.ty, SemanticType::CheckedReference { .. }) {
            continue;
        }
        let source = match &cell.storage {
            SemanticStorageFact::Local(SemanticLocalSlot::Parameter { position }) =>
                IncomingSource::Parameter { position: *position, ty: cell.ty.clone() },
            SemanticStorageFact::Module(_) => IncomingSource::Module { storage: cell.storage.clone(), ty: cell.ty.clone() },
            _ => continue,
        };
        let origin = lower.origin(OriginKey::Slot(cell.storage.clone()));
        let loan = Loan(sites.len() + call_loans.len() + index_ports.len() + incoming_loans.len());
        incoming_loans.entry(origin).or_insert(IncomingLoan { loan, origin, source });
    }

    let closures = access.closures.iter().map(|closure| {
        let at = points.get(&closure.point).copied().ok_or(LoweringError::InvalidPoint)?;
        Ok(ClosureConnection { at, construction: closure.clone() })
    }).collect::<Result<_, LoweringError>>()?;
    let qualified_fields = access.qualifiers.iter().filter_map(|row| match &row.receiver {
        ownership_prepare::QualifiedReceiver::Field { construction, field } => Some((construction, field, &row.allocator)),
        _ => None,
    }).map(|(point, field, allocator)| {
        Ok(QualifiedFieldSite {
            at: points.get(point).copied().ok_or(LoweringError::InvalidPoint)?,
            field: field.clone(), allocator: allocator.clone(),
        })
    }).collect::<Result<Vec<_>, LoweringError>>()?;
    let bindings = lower_binding_sites(&access, &points)?;
    let completion = points.get(&access.flow.completion).copied().ok_or(LoweringError::InvalidPoint)?;
    let qualified_field_routes = super::ownership_subplaces::route_qualified_fields(
        session, root, &access, &transports, &value_joins, &ordered_points, completion)?;
    let region_selectors = access.region_releases.iter().enumerate()
        .map(|(index, (point, _))| (*point, index)).collect::<HashMap<_, _>>();
    let resource_observations = access.resource_intents.into_iter().map(|(point, intent)| {
        let reference = match intent {
            ResourceIntent::ReleaseChecked { reference } | ResourceIntent::Invalidate { reference }
            | ResourceIntent::Rebind { reference, .. } => Some(reference),
            ResourceIntent::ReleaseAll { allocator } if region_selectors.get(&point).is_some_and(|&index|
                access.region_releases[index].1.via_checked_reference) => Some(allocator),
            _ => None,
        };
        let checked_origin = match reference {
            Some(SemanticNode::Expression(ordinal)) => {
                let value = lower.value(ordinal, 0);
                lower.uses.insert((point, value));
                Some(value)
            }
            Some(_) => return Err(LoweringError::InvalidPoint),
            None => None,
        };
        Ok(ResourceObservation { intent, point: points[&point], checked_origin,
            region_selection: region_selectors.get(&point).copied() })
    }).collect::<Result<_, _>>()?;
    let checked_returns = if completes {
        retain_return_origins(session, root, &access.flow, &declared_outputs, &mut lower)?
            .into_iter().map(|(position, point, origin)| (position, points[&point], origin)).collect()
    } else {
        Vec::new()
    };
    let projected_returns = projected_returns.into_iter().map(|(demand, path)| {
        let origin = lower.origin(path.origin());
        lower.uses.insert((access.flow.completion, origin));
        (demand, completion, origin)
    }).collect();
    let projected_arguments = projected_arguments.into_iter().map(|(demand, point, path)| {
        let origin = lower.origin(path.origin());
        lower.uses.insert((point, origin));
        (demand, points[&point], origin)
    }).collect();
    let produced = lower.effects.values().flat_map(|effects| &effects.assignments)
        .chain(lower.edge_copies.values().flatten())
        .map(|assignment| assignment.destination)
        .chain(incoming_loans.keys().copied())
        .collect::<HashSet<_>>();
    if lower.keys.iter().any(|(key, value)| lower.unresolved.contains(key) || !produced.contains(value)) {
        return Err(LoweringError::UnsupportedReferenceTransport);
    }
    let mut uses = lower.uses.into_iter().map(|(point, origin)| (points[&point], origin)).collect::<Vec<_>>();
    uses.sort_unstable();
    let edge_guards = access.flow.edges.iter().map(|edge| edge.guard).collect();
    let mut impossible = BTreeSet::new();
    let mut allocation_address_guards = HashMap::new();
    let fallible: HashSet<_> = bindings.iter().filter(|binding| binding.success_edge.is_some())
        .map(|binding| &binding.storage).collect();
    let address_storage: HashMap<_, _> = if fallible.is_empty() {
        HashMap::new()
    } else {
        access.places.iter().filter_map(|row| {
            let Flow::Execute(SemanticNode::Expression(ordinal)) = row.point else { return None; };
            let PlaceRoot::Storage(ref storage) = row.place.root else { return None; };
            (matches!(row.intent, AccessIntent::Borrow(_)) && row.place.steps.is_empty() && fallible.contains(storage))
                .then_some((ordinal, storage))
        }).collect()
    };
    let mut classified_conditions = HashMap::new();
    for (edge, row) in access.flow.edges.iter().enumerate() {
        let SemanticFlowGuard::Boolean { condition, value } = row.guard else { continue; };
        let (_, _, known) = ownership_prepare::operation(session, root, condition)?;
        if !address_storage.is_empty() {
            let comparison = match classified_conditions.entry(condition) {
                std::collections::hash_map::Entry::Occupied(row) => *row.get(),
                std::collections::hash_map::Entry::Vacant(row) => *row.insert(
                    ownership_prepare::whole_address_null_condition(session, root, condition)?),
            };
            if let Some((address, equals_null)) = comparison {
                if let Some(&storage) = address_storage.get(&address) {
                    allocation_address_guards.insert(edge, (storage.clone(), value != equals_null));
                }
            }
        }
        if let Some(SemanticConstant::Boolean(known)) = known {
            if known != value {
                impossible.insert(edge);
            }
        }
    }
    let graph = Graph {
        points: points.len(),
        impossible: std::sync::Arc::new(impossible),
        origins: lower.keys.len(),
        entry: points[&access.flow.entry],
        incoming_loans: incoming_loans.values().map(|port| Issuance {
            origin: port.origin, loan: port.loan,
        }).collect(),
        uses,
        edges: access.flow.edges.into_iter().enumerate().map(|(index, edge)| {
            let effects = lower.effects.get(&edge.from);
            let assignments = effects.into_iter().flat_map(|effects| &effects.assignments)
                .chain(lower.edge_copies.get(&index).into_iter().flatten())
                .map(|row| Assignment { destination: row.destination, sources: row.sources.clone() }).collect();
            Edge {
                from: points[&edge.from],
                to: points[&edge.to],
                assignments,
                issues: effects.map_or_else(Vec::new, |effects| effects.issues.iter()
                    .map(|row| Issuance { origin: row.origin, loan: row.loan }).collect()),
            }
        }).collect(),
    };
    let mut incoming_loans = incoming_loans.into_values().collect::<Vec<_>>();
    incoming_loans.sort_unstable_by_key(|port| port.loan);
    let points_at_terminal = points.get(&SemanticFlowPoint::Terminal).copied();
    // Empty source assignments also represent kills and unresolved writes.
    // Only a typed authored null occurrence is a proven null value.
    let authored_null_values = lower.authored_null_values.into_iter()
        .map(|(point, origin)| (points[&point], origin)).collect();
    let assignment_destinations = access.block_assignments.into_iter()
        .map(|group| (group.previous, group.destinations))
        .chain(access.expression_assignments.into_iter().map(|group| (group.previous, group.destinations)))
        .filter(|(_, places)| places.len() > 1)
        .collect();
    Ok(LocalOriginFacts { formal_types, direct_null_installs,
        root: root.clone(), context, resource_anchors: std::sync::OnceLock::new(), origin_anchors: std::sync::OnceLock::new(), graph, keys: lower.keys, authored_null_values, points, point_anchors: ordered_points, edge_guards, allocation_address_guards, topology: std::sync::OnceLock::new(), sites, places: access.places, assignment_destinations, incoming_loans, call_loans, index_ports, calls,
        projected_call_outputs, projected_formal_inputs, checked_returns, projected_returns, projected_arguments, resource_observations,
        region_releases: access.region_releases.into_iter().map(|(_, selection)| selection).collect(),
        completion, terminal: points_at_terminal, bindings, qualified_fields, qualified_field_routes, value_sources: access.value_sources, local_value_results: access.local_value_results, value_joins, dynamic_references, dynamic_writes, descriptor_subplaces, transfers: transports, old_value_backing_moves, old_value_discards, closures,
    })
}

/// Possible provenance for a returned reference. This does not establish
/// that a local allocation may escape, that a reference is non-null, or
/// that a caller may inherit the underlying obligation.
fn returned_loan_candidates(facts: &LocalOriginFacts, solver: &mut Origins<'_>) -> BTreeMap<usize, Vec<Loan>> {
    facts.checked_returns.iter().map(|&(position, point, origin)| {
        (position, reaching_loans(solver, point, origin))
    }).collect()
}

/// A checked resource operand's provenance graph. Keep every loan and
/// reborrow step: a matching allocation root alone is not release authority.
#[derive(Debug, Default, Eq, PartialEq)]
pub(super) struct ResourceProvenance {
    pub(super) roots: BTreeSet<Loan>,
    /// Whole local bindings that can designate storage. A proper subplace
    /// still needs its own aggregate transport and allocator evidence.
    pub(super) exact_binding_roots: BTreeMap<Loan, usize>,
    pub(super) projected_roots: BTreeMap<Loan, super::ownership_subplaces::Path>,
    pub(super) external: BTreeSet<Loan>,
    pub(super) operand: Vec<Loan>,
    pub(super) incomplete: bool,
}

pub(super) fn reaching_loans(solver: &mut Origins<'_>, point: Point, origin: Origin) -> Vec<Loan> {
    let proposed = solver.candidate_loans(point, origin).collect::<Vec<_>>();
    proposed.into_iter().filter(|&loan|
        solver.resolve_live(Candidate { point, origin, loan }) == OriginVerdict::ReachesPoint
    ).collect()
}

pub(super) fn reaching_grants(solver: &mut Origins<'_>, point: Point, origin: Origin) -> Vec<Loan> {
    let candidates = solver.candidate_loans(point, origin).collect::<Vec<_>>();
    candidates.into_iter().filter(|&loan|
        solver.reaches_with_grant(point, (origin, loan), (origin, loan))).collect()
}

/// Query only the checked operands of real resource operations and follow
/// their contributing parent loans at each issuance, not the current point.
/// Separate unresolved boundaries from opaque raw roots; neither is local
/// evidence. A cycle also cannot serve as its own evidence.
fn binding_root_index(facts: &LocalOriginFacts) -> HashMap<&SemanticStorageFact, Option<usize>> {
    let mut bindings = HashMap::new();
    for (index, site) in facts.bindings.iter().enumerate() {
        bindings.entry(&site.storage).and_modify(|prior| *prior = None).or_insert(Some(index));
    }
    bindings
}

fn resource_provenance(
    facts: &LocalOriginFacts,
    solver: &mut Origins<'_>,
) -> Vec<(ResourceObservation, Option<ResourceProvenance>)> {
    let binding_roots = binding_root_index(facts);
    let mut parent_loans = HashMap::new();
    facts.resource_observations.iter().copied().map(|observation| {
        let trace = observation.checked_origin.map(|origin| {
            checked_provenance(facts, solver, &binding_roots, &mut parent_loans, observation.point, origin)
        });
        (observation, trace)
    }).collect()
}

fn checked_provenance(
    facts: &LocalOriginFacts,
    solver: &mut Origins<'_>,
    binding_roots: &HashMap<&SemanticStorageFact, Option<usize>>,
    parent_loans: &mut HashMap<Loan, Vec<Loan>>,
    point: Point,
    origin: Origin,
) -> ResourceProvenance {
    let operand = reaching_loans(solver, point, origin);
    let mut work = operand.iter().copied().collect::<VecDeque<_>>();
    let mut trace = ResourceProvenance { incomplete: operand.is_empty(), operand, ..Default::default() };
    let mut seen = BTreeSet::new();
    let mut issued_grants = Vec::new();
    while let Some(loan) = work.pop_front() {
        if !seen.insert(loan) {
            continue;
        }
        match facts.sites.get(loan.0).filter(|site| site.loan == loan) {
            Some(site) => match &site.place.root {
                PlaceRoot::Storage(storage) => {
                    trace.roots.insert(loan);
                    if site.place.steps.is_empty() {
                        if let Some(binding) = binding_roots.get(storage).copied().flatten() {
                            trace.exact_binding_roots.insert(loan, binding);
                        }
                    } else if let Some(path) = super::ownership_subplaces::place_path(&site.place) {
                        trace.projected_roots.insert(loan, path);
                    }
                }
                PlaceRoot::Captured(_) => { trace.roots.insert(loan); }
                PlaceRoot::CheckedReference { value: SemanticNode::Expression(occurrence), .. } => {
                    let parents = parent_loans.entry(loan).or_insert_with(||
                        facts.keys.get(&OriginKey::Value { occurrence: *occurrence, output: 0 })
                            .map_or_else(Vec::new, |&origin| reaching_loans(solver, site.creation, origin)));
                    trace.incomplete |= parents.is_empty();
                    work.extend(parents.iter().copied());
                    issued_grants.push(loan);
                }
                PlaceRoot::CheckedReference { .. } | PlaceRoot::RawPointer { .. } =>
                    trace.incomplete = true,
            },
            None => {
                if facts.incoming_loans.iter().any(|row| row.loan == loan)
                    || facts.call_loans.iter().any(|row| row.loan == loan)
                {
                    trace.external.insert(loan);
                } else {
                    trace.incomplete = true;
                }
            }
        }
    }
    // Loops can feed earlier issues of the same site back to the
    // point. Retain those edges and require a later path-sensitive
    // consumer rather than claiming a timeless release authority.
    let mut active = BTreeMap::new();
    for child in issued_grants {
        active.entry(child).or_insert(0usize);
        for &parent in &parent_loans[&child] {
            *active.entry(parent).or_default() += 1;
        }
    }
    let mut leaves: VecDeque<_> = active.iter().filter_map(|(&loan, &count)| (count == 0).then_some(loan)).collect();
    let mut unprocessed = active.len();
    while let Some(loan) = leaves.pop_front() {
        unprocessed -= 1;
        for parent in parent_loans.get(&loan).into_iter().flatten() {
            let Some(count) = active.get_mut(parent) else { continue; };
            *count -= 1;
            if *count == 0 {
                leaves.push_back(*parent);
            }
        }
    }
    trace.incomplete |= unprocessed != 0;
    trace
}

/// Snapshot-local call entries and exits. Use the same path refinement
/// as ordinary accesses; coarse candidates are not executable return
/// evidence. The context solver substitutes only these actual ports.
pub(super) struct CallPorts {
    pub(super) arguments: Vec<BTreeMap<usize, Vec<Loan>>>,
    pub(super) outputs: BTreeMap<usize, Vec<Loan>>,
    projected_arguments: Vec<Vec<Loan>>,
    projected_outputs: Vec<Vec<Loan>>,
}

impl CallPorts {
    pub(super) fn projected_arguments<'a>(&'a self, local: &'a LocalOriginFacts)
        -> impl Iterator<Item = (&'a ProjectedArgumentDemand, &'a [Loan])> {
        debug_assert_eq!(self.projected_arguments.len(), local.projected_arguments.len());
        local.projected_arguments.iter().zip(&self.projected_arguments)
            .map(|((demand, _, _), loans)| (demand, loans.as_slice()))
    }

    pub(super) fn projected_outputs<'a>(&'a self, local: &'a LocalOriginFacts)
        -> impl Iterator<Item = (&'a ProjectedReturnDemand, &'a [Loan])> {
        debug_assert_eq!(self.projected_outputs.len(), local.projected_returns.len());
        local.projected_returns.iter().zip(&self.projected_outputs)
            .map(|((demand, _, _), loans)| (demand, loans.as_slice()))
    }
}

fn call_ports(
    facts: &LocalOriginFacts,
    solver: &mut Origins<'_>,
    outputs: BTreeMap<usize, Vec<Loan>>,
    reached: fn(&mut Origins<'_>, Point, Origin) -> Vec<Loan>,
) -> CallPorts {
    let arguments = facts.calls.iter().map(|row| row.arguments.iter().map(|(&position, &origin)|
        (position, reached(solver, row.point, origin))).collect()
    ).collect();
    let projected_arguments = facts.projected_arguments.iter().map(|(_, point, origin)|
        reached(solver, *point, *origin)
    ).collect();
    let projected_outputs = facts.projected_returns.iter().map(|(_, point, origin)|
        reached(solver, *point, *origin)
    ).collect();
    CallPorts { arguments, outputs, projected_arguments, projected_outputs }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CapturedCallValue {
    pub(super) invocation: usize,
    pub(super) construction: usize,
    pub(super) slot: usize,
    pub(super) point: Point,
    pub(super) source: SemanticCaptureFact,
    /// The selected outer activation needs real substitution when it
    /// belongs to another execution or is not known from this body.
    pub(super) origin: Option<Origin>,
    pub(super) possible_loans: Vec<Loan>,
    pub(super) possible_grants: Vec<Loan>,
    /// Reachable earlier invocations sharing this cell, not proof that they
    /// wrote it. Consulted when substituting the selected capture in
    /// a returned-reference port or an observed referent effect.
    pub(super) preceding_shared_calls: Vec<usize>,
    /// Exact empty substitution at this invocation only, not a nullness
    /// verdict about an unknown cell or evidence that an allocation died.
    pub(super) authored_null: bool,
}

fn captured_call_values(
    facts: &LocalOriginFacts,
    descriptors: &[super::ownership_closures::DescriptorObservation],
    cells: &[super::ownership_closures::EnvironmentCell],
    solver: &mut Origins<'_>,
) -> Vec<CapturedCallValue> {
    use super::ownership_closures::DescriptorDemand;
    let mut captures = Vec::new();
    for descriptor in descriptors {
        let DescriptorDemand::Invocation { index } = descriptor.demand else { continue; };
        let point = facts.calls[index].point;
        for &construction in &descriptor.constructions {
            for (slot, cell) in facts.closures[construction].construction.cells.iter().enumerate() {
                if !matches!(cell.ty, SemanticType::CheckedReference { .. }) {
                    continue;
                }
                let origin = (cell.owner == facts.root).then(||
                    facts.keys.get(&OriginKey::Slot(cell.storage.clone())).copied()).flatten();
                captures.push(CapturedCallValue {
                    invocation: index, construction, slot, point, source: cell.clone(),
                    origin, possible_loans: Vec::new(), possible_grants: Vec::new(),
                    preceding_shared_calls: Vec::new(), authored_null: false,
                });
            }
        }
    }
    solver.demand(captures.iter().filter_map(|value| value.origin.map(|origin| (value.point, origin))));
    for value in &mut captures {
        if let Some(origin) = value.origin {
            value.possible_loans = reaching_loans(solver, value.point, origin);
            value.possible_grants = reaching_grants(solver, value.point, origin);
            let returns_reference = facts.call_loans.iter().any(|port| port.invocation == value.invocation);
            // Empty grants already map to an open referent effect; only a
            // concrete candidate could otherwise be mistaken for exhaustive.
            if !returns_reference && value.possible_grants.is_empty() { continue; }
            let cell = cells.iter().find(|cell| cell.cell == value.source);
            if let Some(cell) = cell {
                for row in descriptors {
                    let DescriptorDemand::Invocation { index } = row.demand else { continue; };
                    if index == value.invocation && !solver.can_reissue(value.point) { continue; }
                    if !row.constructions.iter().any(|id| cell.descriptors.contains(id)) { continue; }
                    let earlier = facts.calls[index].point;
                    if (earlier == value.point && index != value.invocation)
                        || solver.reaches_after_without_edge(earlier, value.point, |_, prior|
                        prior != earlier && facts.direct_null_installs.contains(&(prior, origin))) {
                        value.preceding_shared_calls.push(index);
                    }
                }
            }
            if returns_reference && !facts.authored_null_values.is_empty() && value.possible_loans.is_empty()
                && value.possible_grants.is_empty() && matches!(value.source.storage, SemanticStorageFact::Local(_))
                && !solver.can_reissue(value.point)
            {
                // The local origin graph does not summarize writes via an
                // escaped cell, another closure invocation, or an alias.
                // Only reuse its all-path null fact with those writers absent.
                let exposed = || facts.places.iter().any(|row|
                    matches!(row.intent, AccessIntent::Borrow(_) | AccessIntent::ExposeRawAddress)
                    && matches!(&row.place.root, PlaceRoot::Storage(storage) if *storage == value.source.storage));
                let selected_here = descriptors.iter().any(|row|
                    row.demand == DescriptorDemand::Invocation { index: value.invocation }
                        && row.constructions.as_slice() == [value.construction]
                        && !row.includes_unresolved && row.invocation_outputs.is_empty()
                        && row.formal_providers.is_empty());
                value.authored_null = selected_here && !exposed()
                    && solver.always_resolved_by(value.point, origin, &HashSet::new(), Some(&facts.authored_null_values))
                    && cell.is_some_and(|cell| cell.placement == super::ownership_closures::CellPlacement::Local)
                    && value.preceding_shared_calls.is_empty();
            }
        }
    }
    captures
}

/// A value can be copied/compared without reading its referent.
/// Ownership must distinguish actual reachability of the backing from
/// transporting the reference value or its publication obligation.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum ReferentIntent {
    Read,
    Write,
    SharedReborrow,
    ExclusiveReborrow,
    RawAddress,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ReferentUse {
    pub(super) at: Point,
    pub(super) mode: ReferentIntent,
    pub(super) origin: Origin,
    pub(super) grants: Vec<Loan>,
}

fn referent_uses(facts: &LocalOriginFacts, solver: &mut Origins<'_>) -> Vec<ReferentUse> {
    facts.places.iter().filter_map(|row| {
        let PlaceRoot::CheckedReference { value: SemanticNode::Expression(occurrence), .. } = &row.place.root
            else { return None; };
        let at = facts.points[&row.point];
        if !solver.is_reachable(at) { return None; }
        let mode = match row.intent {
            AccessIntent::Observe | AccessIntent::CallThroughPlace => ReferentIntent::Read,
            AccessIntent::Write => ReferentIntent::Write,
            AccessIntent::Borrow(ScalarReferenceMutability::Shared) => ReferentIntent::SharedReborrow,
            AccessIntent::Borrow(ScalarReferenceMutability::Mutable) => ReferentIntent::ExclusiveReborrow,
            AccessIntent::ExposeRawAddress => ReferentIntent::RawAddress,
            AccessIntent::Snapshot => return None,
        };
        let origin = *facts.keys.get(&OriginKey::Value { occurrence: *occurrence, output: 0 })?;
        Some(ReferentUse { at, mode, origin, grants: reaching_grants(solver, at, origin) })
    }).collect()
}

/// This is the author's requested transition, not proof it has checked
/// authority or that the raw backend effect meets the allocator contract.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CaptureBoundaryKind {
    Published,
    NeedsEscapeProof,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CapturedPublication {
    pub(super) kind: CaptureBoundaryKind,
    pub(super) pass: Option<(SemanticFlowPoint, usize)>,
    pub(super) descriptor: usize,
    pub(super) source: SemanticCaptureFact,
    pub(super) point: Point,
    pub(super) projection: Option<Vec<super::ownership_subplaces::Segment>>,
    pub(super) origin: Option<Origin>,
    pub(super) possible_loans: Vec<Loan>,
}

pub(super) fn descriptor_pass_site(
    local: &LocalOriginFacts,
    observed: &super::ownership_closures::DescriptorObservation,
) -> Option<(SemanticFlowPoint, usize)> {
    let super::ownership_closures::DescriptorDemand::Pass { transport } = observed.demand else { return None; };
    let TransferTarget::Argument { selection, position } = local.transfers.get(transport)?.target else { return None; };
    Some((*local.point_anchors.get(selection.0)?, position))
}

fn captured_publications(
    facts: &LocalOriginFacts,
    descriptors: &[super::ownership_closures::DescriptorObservation],
    solver: &mut Origins<'_>,
) -> Vec<CapturedPublication> {
    use super::ownership_closures::DescriptorDemand;
    fn has_open_leaves(ty: &SemanticType) -> bool {
        match ty {
            SemanticType::CheckedReference { .. } | SemanticType::Struct { .. }
                | SemanticType::Enum { .. } | SemanticType::TypeParameter(_) | SemanticType::Callable { .. } => true,
            SemanticType::Array { element, .. } | SemanticType::RuntimeArray { element } => has_open_leaves(element),
            SemanticType::Primitive(_) | SemanticType::RawPointer(_) => false,
        }
    }
    let mut uses = Vec::new();
    let mut local_paths = None;
    for observed in descriptors {
        let kind = match observed.demand {
            DescriptorDemand::Publication { .. } | DescriptorDemand::Store { external: true, .. } =>
                CaptureBoundaryKind::Published,
            DescriptorDemand::Pass { .. } | DescriptorDemand::Embed { .. }
                | DescriptorDemand::Store { external: false, .. } => CaptureBoundaryKind::NeedsEscapeProof,
            _ => continue,
        };
        let pass = descriptor_pass_site(facts, observed);
        for &descriptor in &observed.constructions {
            for cell in &facts.closures[descriptor].construction.cells {
                if !has_open_leaves(&cell.ty) { continue; }
                let own = cell.owner == facts.root;
                if matches!(cell.ty, SemanticType::CheckedReference { .. }) {
                    let origin = own.then(|| facts.keys.get(&OriginKey::Slot(cell.storage.clone())).copied()).flatten();
                    uses.push(CapturedPublication { kind, pass, descriptor, source: cell.clone(), point: observed.point,
                        projection: Some(Vec::new()), origin, possible_loans: Vec::new() });
                    continue;
                }
                // A capture of an aggregate keeps demand-driven leaves
                // already known to Prepare. Until there is an exact leaf
                // inventory for this publication, keep the remainder open.
                if own {
                    let by_storage = local_paths.get_or_insert_with(|| {
                        let mut index = HashMap::<_, Vec<_>>::new();
                        for (key, &origin) in &facts.keys {
                            if let OriginKey::Subplace(path) = key {
                                if let Some(storage) = path.storage_root() {
                                    index.entry(storage).or_default().push((path.suffix(), origin));
                                }
                            }
                        }
                        for paths in index.values_mut() { paths.sort_unstable_by_key(|(_, origin)| *origin); }
                        index
                    });
                    for &(path, origin) in by_storage.get(&cell.storage).into_iter().flatten() {
                        uses.push(CapturedPublication { kind, pass, descriptor, source: cell.clone(), point: observed.point,
                            projection: Some(path.to_vec()), origin: Some(origin), possible_loans: Vec::new() });
                    }
                }
                uses.push(CapturedPublication { kind, pass, descriptor, source: cell.clone(), point: observed.point,
                    projection: None, origin: None, possible_loans: Vec::new() });
            }
        }
    }
    solver.demand(uses.iter().filter_map(|row| row.origin.map(|origin| (row.point, origin))));
    for row in &mut uses {
        if let Some(origin) = row.origin {
            row.possible_loans = reaching_loans(solver, row.point, origin);
        }
    }
    uses
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ResourceContinuation {
    /// Index of the authoritative ResourceObservation. Keep the intent
    /// and source provenance there, not cloned onto every continuation.
    pub(super) operation: usize,
    pub(super) edge: usize,
    pub(super) unknown_selector: bool,
    /// Loans actually live past this transition. The operand's final use
    /// at the resource operation itself does not create a continuation.
    pub(super) live_after: BTreeSet<Loan>,
    /// Loans associated with this logical owner or a subplace thereof;
    /// the concrete version and effect still require proof.
    pub(super) candidates_for_changed_owner: BTreeSet<Loan>,
    pub(super) unknown_live_origins: BTreeSet<Loan>,
}

fn resource_continuations(
    facts: &LocalOriginFacts,
    resources: &[(ResourceObservation, Option<ResourceProvenance>)],
    solver: &mut Origins<'_>,
) -> Vec<ResourceContinuation> {
    if resources.is_empty() {
        return Vec::new();
    }
    let topology = facts.topology();
    let mut result = Vec::new();
    let roots = binding_root_index(facts);
    let mut resolved = BTreeMap::new();
    let mut candidates = Vec::new();
    for (operation, (event, trace)) in resources.iter().enumerate() {
        if !solver.is_reachable(event.point) { continue; }
        let mut bindings = BTreeSet::new();
        match event.intent {
            ResourceIntent::AllocateRaw { .. } => continue,
            ResourceIntent::ReleaseAll { .. } => {
                let selected = event.region_selection.map(|index| &facts.region_releases[index]);
                let possible_roots = trace.iter().flat_map(|row| row.roots.iter()).filter_map(|loan|
                    facts.sites.get(loan.0).filter(|site| site.place.steps.is_empty()).map(|site| &site.place.root))
                    .collect::<Vec<_>>();
                for (index, binding) in facts.bindings.iter().enumerate() {
                    let Some(allocator) = &binding.allocator else { continue; };
                    let Some(storage) = &allocator.storage else { continue; };
                    if allocator.projection.is_none() && (selected.filter(|row| row.projection.is_none())
                        .and_then(|operand| operand.storage.as_ref()) == Some(storage)
                        || possible_roots.contains(&storage))
                    {
                        bindings.insert(index);
                    }
                }
            }
            ResourceIntent::ReleaseRaw { .. } => {}
            ResourceIntent::ReleaseChecked { .. } | ResourceIntent::Invalidate { .. } | ResourceIntent::Rebind { .. } => {
                bindings.extend(trace.iter().flat_map(|row| row.exact_binding_roots.values().copied()));
            }
        }
        bindings.extend(trace.iter().flat_map(|row| row.projected_roots.values()).filter_map(|path|
            path.storage_root().and_then(|root| roots.get(root).copied().flatten())));
        let unknown_selector = match event.intent {
            // Raw/region identity is not implied by a slot or nominal type.
            ResourceIntent::ReleaseRaw { .. } | ResourceIntent::ReleaseAll { .. } => true,
            _ => !trace.as_ref().is_some_and(|trace| !trace.incomplete && trace.external.is_empty()
                && trace.roots.len() == trace.exact_binding_roots.len() + trace.projected_roots.len()),
        };
        for &edge in topology.outgoing(event.point) {
            let successor = facts.graph.edges[edge].to;
            candidates.extend(solver.candidates_at(successor));
            let live_after = candidates.drain(..).filter_map(|(loan, origin)|
                solver.reaches_via(edge, origin, loan).then_some(loan)).collect::<BTreeSet<_>>();
            let mut candidates_for_changed_owner = BTreeSet::new();
            let mut unknown_live_origins = BTreeSet::new();
            for &loan in &live_after {
                let known = resolved.entry(loan).or_insert_with(|| resolved_loan_place(facts, solver, loan));
                match known.as_ref().map(|place| &place.root) {
                    Some(PlaceRoot::Storage(storage)) if roots.get(storage).copied().flatten()
                        .is_some_and(|binding| bindings.contains(&binding))
                        => { candidates_for_changed_owner.insert(loan); }
                    Some(PlaceRoot::Storage(storage))
                        if !unknown_selector && roots.get(storage).copied().flatten().is_some() => (),
                    _ => { unknown_live_origins.insert(loan); }
                }
            }
            result.push(ResourceContinuation { operation, edge, unknown_selector,
                live_after, candidates_for_changed_owner, unknown_live_origins });
        }
    }
    result
}

pub(super) struct BodyObservations {
    pub(super) call_ports: CallPorts,
    pub(super) grant_ports: CallPorts,
    pub(super) descriptors: Vec<super::ownership_closures::DescriptorObservation>,
    pub(super) captured_call_values: Vec<CapturedCallValue>,
    pub(super) captured_publications: Vec<CapturedPublication>,
    pub(super) confined_passes: HashMap<(SemanticFlowPoint, usize),
        super::ownership_environment::ConfinedDescriptorPass>,
    pub(super) environment_cells: Vec<super::ownership_closures::EnvironmentCell>,
    pub(super) moved_storage: Vec<MoveCandidate>,
    pub(super) unresolved_transfers: Vec<usize>,
    pub(super) reachable_dynamic_reads: Vec<SemanticFlowPoint>,
    pub(super) reachable_dynamic_writes: Vec<SemanticFlowPoint>,
    pub(super) moved_uses: Vec<PossibleMovedUse>,
    pub(super) resources: Vec<(ResourceObservation, Option<ResourceProvenance>)>,
    resource_continuations: Vec<ResourceContinuation>,
    pub(super) reachable_calls: BTreeSet<usize>,
    pub(super) reachable_qualified_fields: BTreeSet<usize>,
    pub(super) referent_uses: Vec<ReferentUse>,
    pub(super) reborrow_grants: BTreeMap<Loan, Vec<Loan>>,
    pub(super) borrow_candidates: Vec<PotentialBorrowConflict>,
    pub(super) access_candidates: Vec<PotentialAccessConflict>,
    pub(super) assignment_concerns: Vec<(SemanticFlowPoint, ownership_prepare::PlaceRelation)>,
    pub(super) scalar_placements: Vec<super::ownership_resources::ScalarPlacement>,
    pub(super) frame_slots: std::sync::OnceLock<Vec<bool>>,
    pub(super) stats: PrecisionStats,
    #[cfg(test)]
    pub(super) direct_read_work: super::ownership_direct_receipt::Work,
}

/// Share one coarse/liveness index across the requests for a prepared
/// body, refining only the issues and operands actually demanded. These
/// observations are not an acceptance verdict: incoming authority and
/// reached allocation state are handled by subsequent consumers.
impl BodyObservations {
    /// The producer groups all continuation rows in authored operation
    /// order. Use that ordered range without copying a second index.
    pub(super) fn continuations_at(&self, operation: usize) -> impl Iterator<Item = &ResourceContinuation> {
        let rows = &self.resource_continuations;
        let start = rows.partition_point(|row| row.operation < operation);
        rows[start..].iter().take_while(move |row| row.operation == operation)
    }

    fn pass_is_confined(&self, pass: Option<(SemanticFlowPoint, usize)>, cell: &SemanticCaptureFact) -> bool {
        let Some((selected, position)) = pass else { return false; };
        self.confined_passes.get(&(selected, position)).is_some_and(|row| row.cells.contains(cell))
    }

    pub(super) fn escaping_captures(&self) -> impl Iterator<Item = &CapturedPublication> {
        self.captured_publications.iter().filter(|row|
            row.kind == CaptureBoundaryKind::Published || !self.pass_is_confined(row.pass, &row.source))
    }

    pub(super) fn environment_cell_may_escape(
        &self, local: &LocalOriginFacts, cell: &super::ownership_closures::EnvironmentCell,
    ) -> bool {
        !cell.publications.is_empty() || cell.pending_uses.iter().any(|&index|
            !self.pass_is_confined(self.descriptors.get(index).and_then(|row| descriptor_pass_site(local, row)), &cell.cell))
    }
}

pub(super) fn observe_body(
    facts: &LocalOriginFacts,
    mut compare_indexes: impl FnMut(Point, SemanticNode, SemanticNode) -> IndexRelation,
) -> BodyObservations {
    observe_body_anchored(facts, |row| compare_indexes(row.at, row.left.1, row.right.1))
}

pub(super) fn observe_body_anchored(
    facts: &LocalOriginFacts,
    compare_indexes: impl FnMut(IndexComparison<Point>) -> IndexRelation,
) -> BodyObservations {
    observe_body_with_descriptors(facts, super::ownership_closures::observe_descriptors(facts), compare_indexes)
}

pub(super) fn observe_body_with_descriptors(
    facts: &LocalOriginFacts,
    descriptors: Vec<super::ownership_closures::DescriptorObservation>,
    compare_indexes: impl FnMut(IndexComparison<Point>) -> IndexRelation,
) -> BodyObservations {
    let (solver, direct_reads) = super::ownership_direct_receipt::DirectReads::observe(facts);
    observe_body_from_origins(facts, descriptors, compare_indexes, solver, direct_reads)
}

fn observe_body_from_origins(
    facts: &LocalOriginFacts,
    descriptors: Vec<super::ownership_closures::DescriptorObservation>,
    mut compare_indexes: impl FnMut(IndexComparison<Point>) -> IndexRelation,
    mut solver: Origins<'_>,
    mut direct_reads: super::ownership_direct_receipt::DirectReads,
) -> BodyObservations {
    let environment_cells = super::ownership_closures::environment_cells(facts, &descriptors, |point| solver.is_reachable(point));
    let captured_call_values = captured_call_values(facts, &descriptors, &environment_cells, &mut solver);
    let captured_publications = captured_publications(facts, &descriptors, &mut solver);
    let mut borrow_candidates = Vec::new();
    for issued in &facts.sites {
        let probe = Probe { point: issued.creation, place: &issued.place,
            excludes: Some(issued.loan), needs_exclusive: issued.mode == ScalarReferenceMutability::Mutable };
        let candidates = refine_conflicts(facts, &mut solver, probe, None, &mut compare_indexes);
        borrow_candidates.extend(candidates.into_iter().map(|row| PotentialBorrowConflict {
            issuer: issued.loan, existing: row.loan, carrier: row.carrier,
            location: issued.creation, overlap: row.overlap,
            checked: row.checked,
        }));
    }
    let mut access_candidates = Vec::new();
    for (observation, row) in facts.places.iter().enumerate() {
        let needs_exclusive = match row.intent {
            AccessIntent::Write => true,
            AccessIntent::Observe | AccessIntent::CallThroughPlace => false,
            // A plain snapshot captures only available previous values.
            AccessIntent::Snapshot | AccessIntent::Borrow(_) | AccessIntent::ExposeRawAddress => continue,
        };
        let probe = Probe { point: facts.points[&row.point], place: &row.place, excludes: None, needs_exclusive };
        let receipt = match (&row.intent, &row.place.root) {
            (AccessIntent::Observe, PlaceRoot::CheckedReference { value: SemanticNode::Expression(id), .. })
                if row.place.steps.is_empty() => facts.keys.get(&OriginKey::Value { occurrence: *id, output: 0 })
                    .and_then(|&origin| direct_reads.at(probe.point, origin)),
            _ => None,
        };
        let candidates = refine_conflicts(facts, &mut solver, probe, receipt, &mut compare_indexes);
        access_candidates.extend(candidates.into_iter().map(|row| PotentialAccessConflict {
            observation, active: row.loan, carrier: row.carrier, overlap: row.overlap, checked: row.checked,
        }));
    }
    let returns = returned_loan_candidates(facts, &mut solver);
    let reachable_qualified_fields = facts.qualified_fields.iter().enumerate().filter_map(|(index, row)|
        solver.is_reachable(row.at).then_some(index)).collect();
    let reachable_calls = facts.calls.iter().enumerate().filter_map(|(index, row)|
        solver.is_reachable(row.point).then_some(index)).collect();
    let referent_uses = referent_uses(facts, &mut solver);
    let reborrow_grants = facts.sites.iter().filter_map(|site| {
        let PlaceRoot::CheckedReference { value: SemanticNode::Expression(occurrence), .. } = &site.place.root
            else { return None; };
        let origin = facts.keys.get(&OriginKey::Value { occurrence: *occurrence, output: 0 })?;
        Some((site.loan, reaching_grants(&mut solver, site.creation, *origin)))
    }).collect();
    let resources = resource_provenance(facts, &mut solver);
    let resource_continuations = resource_continuations(facts, &resources, &mut solver);
    let grant_returns = facts.checked_returns.iter().map(|&(position, point, origin)|
        (position, reaching_grants(&mut solver, point, origin))
    ).collect();
    let grant_ports = call_ports(facts, &mut solver, grant_returns, reaching_grants);
    let call_ports = call_ports(facts, &mut solver, returns, reaching_loans);
    let (mut moved_storage, mut unresolved_transfers) = move_candidates(facts);
    moved_storage.retain(|row| solver.is_reachable(row.at));
    unresolved_transfers.retain(|&index| solver.is_reachable(facts.transfers[index].commit));
    let reachable_dynamic_reads = facts.dynamic_references.iter().map(|row| row.at)
        .filter(|at| solver.is_reachable(facts.points[at])).collect();
    let reachable_dynamic_writes = facts.dynamic_writes.iter().map(|row| row.at)
        .filter(|at| solver.is_reachable(facts.points[at])).collect();
    let moved_uses = moved_accesses(facts, &solver, &moved_storage, &mut compare_indexes);
    let assignment_concerns = super::ownership_conflicts::frozen_assignment_concerns(
        facts, &mut solver, &mut compare_indexes);
    let scalar_placements = super::ownership_resources::scalar_placements(facts, &mut solver, &reborrow_grants, &mut direct_reads);
    BodyObservations { call_ports, grant_ports, resources, borrow_candidates, access_candidates, assignment_concerns, descriptors,
        #[cfg(test)]
        direct_read_work: direct_reads.work,
        captured_call_values, captured_publications, confined_passes: HashMap::new(), environment_cells, resource_continuations, reachable_calls, reachable_qualified_fields, referent_uses, reborrow_grants, moved_storage, unresolved_transfers, reachable_dynamic_reads, reachable_dynamic_writes, moved_uses, scalar_placements, frame_slots: std::sync::OnceLock::new(), stats: solver.stats() }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scalar::SemanticAssignmentSite;
    use crate::scalar::{
        derive_scalar_declarations_from_cst, prepare_scalar_project, ScalarPreparationInputs,
        ScalarTargetLayout, SemanticBodyId,
    };
    use wosy_syntax::SourceIdentity;

    fn prepare(declarations: &str) -> (super::super::PreparedScalarProject, SemanticExecutionAddress) {
        let source = SourceIdentity::new("project".into(), "pkg".into(), "main.w".into(), "r1".into());
        let parsed = crate::parse_source(source.clone(), format!("%%start\n{declarations}\n%%end"), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "inspect".into() };
        let super::super::SemanticLookup::Found(templates) = prepared.semantic_templates(&id).result else {
            panic!("missing inspect template");
        };
        let [template] = templates.as_slice() else { panic!("expected one inspect template"); };
        let root = SemanticExecutionAddress::Callable(template.id.clone());
        (prepared, root)
    }

    #[test]
    fn exact_prepared_value_binding_needs_no_generated_release() {
        use crate::scalar::ownership_analysis::{derive, BodyDerivation, ResourcePort};
        use crate::scalar::ownership_emission::{LocalPlacement, LocalStoragePlan, NamedDisposition};
        let (prepared, root) = prepare("u8() inspect = fn { u8 value = 7; value };");
        let template = prepared.bind_emission_template(0, 0, None).expect("already chosen Prepare row");
        let emitter_address = SemanticExecutionAddress::Callable(template);
        assert_eq!(root, emitter_address);
        let context = Context::validated(&emitter_address, None).expect("concrete body");
        let result = derive(&prepared, [context.clone()], |_, _| super::super::ownership_prepare::IndexRelation::Unknown);
        let Some(BodyDerivation::Observed { local, .. }) = result.bodies.get(&context) else {
            panic!("expected prepared local dataflow");
        };
        let [receiver] = local.resource_ports().bindings.as_slice() else { panic!("expected one binding"); };
        let result = result.local_emission_plan(&context, &[LocalStoragePlan {
            receiver: receiver.clone(), placement: LocalPlacement::Value,
        }]).expect("plain scalar is proved value-only");
        let result = result.bind(&prepared, &context).expect("bound to exact Prepare snapshot");
        let [stored] = result.storage() else { panic!("expected exactly one placement"); };
        assert_eq!(&stored.receiver, receiver);
        assert!(matches!(stored.receiver, ResourcePort::Binding { .. }));
        assert_eq!(result.named_retirement(receiver), Ok(NamedDisposition::ValueOnly));
        for (index, edge) in local.graph.edges.iter().enumerate() {
            let edge = super::super::SemanticFlowEdge { from: local.point_anchors[edge.from.0],
                to: local.point_anchors[edge.to.0], guard: local.edge_guards[index] };
            assert_eq!(result.releases_on(edge).count(), 0);
        }
    }

    #[test]
    fn qualified_field_element_publication_uses_its_own_installed_descriptor() {
        use super::super::ownership_analysis::{derive, edge_anchor, BodyDerivation};
        use super::super::ownership_emission::{LocalPlacement, LocalStoragePlan};
        for (address, closure, accepts) in [
            ("packet.body[0]", "", true),
            ("packet.sibling", "", false),
            ("packet.body[0]", "u8() peek = fn { packet.sibling }; peek();", true),
            ("packet.body[0]", "unit() replace = fn { packet.body = [8, 9]; }; replace();", false),
        ] {
            let (prepared, root) = prepare(&format!(r#"
struct Heap {{ *?u8(u64, u64) alloc; unit(*?u8) free; }}
struct Packet {{ u8[] body; u8 sibling; }}
*u8() inspect = fn {{
    Heap heap = {{
        .alloc = fn(size, align) {{ unsafe {{ core.alloc(size, align, core.global_region()) }} }};
        .free = fn(address) {{ unsafe {{ core.free(address, core.global_region()); }} }};
    }};
    Packet packet = {{ $heap .body = [7, 9]; .sibling = 1; }};
    {closure}
    &{address}
}};
"#));
            let context = Context::validated(&root, None).unwrap();
            let derived = derive(&prepared, [context.clone()], |_, _| IndexRelation::Unknown);
            let Some(BodyDerivation::Observed { local, .. }) = derived.bodies.get(&context) else {
                panic!("the typed field qualifier did not lower");
            };
            let [site] = local.qualified_fields.as_slice() else { panic!("one independently qualified field"); };
            let [edge] = local.topology().outgoing(site.at) else { panic!("one field installation continuation"); };
            let [port] = local.resource_ports().fields.as_slice() else { panic!("one field allocation identity"); };
            let allocation = LocalStoragePlan { receiver: port.clone(),
                placement: LocalPlacement::Owned(edge_anchor(local, *edge).unwrap()) };
            let publication = derived.qualified_element_emission_plan(&context, &allocation, 0);
            if accepts {
                let publication = publication.unwrap_or_else(|why| panic!("{address} with {closure}: {why:?}"));
                let (_, result) = publication.bind(&prepared, &context).unwrap();
                assert_eq!(result.field, allocation.receiver);
                assert_eq!(result.descriptor.suffix().len(), 1);
                assert!(!result.handoffs.is_empty());
            } else {
                assert!(publication.is_err(), "this path cannot transport the original backing: {address} with {closure}");
            }
        }
    }

    #[test]
    fn merged_fallible_scope_uses_the_existing_materialization_receipt() {
        use super::super::ownership_analysis::{derive, edge_anchor, BodyDerivation, ReleaseGuard};
        use super::super::ownership_emission::{LocalPlacement, LocalStoragePlan};
        let (prepared, root) = prepare(r#"
struct Packet { u8 value; }
unit() inspect = fn {
    Packet packet =? { .value = 7; };
    &packet;
};
"#);
        let context = Context::validated(&root, None).expect("prepared root");
        let analysis = derive(&prepared, [context.clone()], |_, _| IndexRelation::Unknown);
        let BodyDerivation::Observed { local, .. } = &analysis.bodies[&context] else { panic!("typed body"); };
        let receiver = &local.resource_ports().bindings[0];
        let birth = edge_anchor(local, local.bindings[0].success_edge.expect("prepared success edge")).unwrap();
        let plan = analysis.local_emission_plan(&context, &[LocalStoragePlan {
            receiver: receiver.clone(), placement: LocalPlacement::Owned(birth),
        }]).expect("lexical cleanup remains conditional on real materialization");
        let bound = plan.bind(&prepared, &context).expect("same snapshot");
        let mut releases = (0..local.graph.edges.len()).flat_map(|index|
            bound.releases_on(edge_anchor(local, index).unwrap()));
        let cleanup = releases.next().expect("one implicit cleanup");
        assert!(releases.next().is_none());
        assert_eq!(cleanup.guard, ReleaseGuard::MaterializedAt(birth));
    }

    #[test]
    fn direct_return_from_fallible_storage_publishes_only_its_actual_receipt() {
        use super::super::ownership_analysis::{derive, edge_anchor, local_reference_owner_handoff, BodyDerivation, ReleaseGuard};
        use super::super::ownership_resources::Placement;
        let (prepared, root) = prepare(r#"
struct Packet { u8 value; }
*Packet() inspect = fn {
    Packet packet =? { .value = 7; };
    &packet
};
"#);
        let context = Context::validated(&root, None).expect("prepared root");
        let analysis = derive(&prepared, [context.clone()], |_, _| IndexRelation::Unknown);
        let BodyDerivation::Observed { local, observed, .. } = &analysis.bodies[&context] else { panic!("typed owner"); };
        let materialization = local.bindings[0].success_edge.expect("prepared successful materialization");
        let plan = local_reference_owner_handoff(local, observed, Placement { receiver: 0, materialization }, 0)
            .expect("direct address can publish its exact optional backing");
        assert!(!plan.owns_on_all_normal_returns);
        assert!(plan.local_releases.is_empty());
        let [publication] = plan.returned_owner.as_slice() else { panic!("one owner publication"); };
        assert_eq!(publication.guard, ReleaseGuard::MaterializedAt(edge_anchor(local, materialization).unwrap()));
    }

    #[test]
    fn captured_reference_reset_to_authored_null_has_no_possible_return_backing() {
        use super::super::ownership_analysis::{derive_from_roots, BodyDerivation};
        let (prepared, root) = prepare(r#"
*u8(*u8) inspect = fn(input) {
    *u8 current = input;
    *u8() read = fn { current };
    current = null;
    read()
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let closed = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None)
            .expect("prepared lexical invocation");
        let BodyDerivation::Observed { local, observed, .. } = &closed.analysis.bodies[&caller]
            else { panic!("expected caller"); };
        let [capture] = observed.captured_call_values.as_slice() else { panic!("one lexical cell"); };
        assert!(capture.possible_loans.is_empty() && capture.possible_grants.is_empty());
        let solver = Origins::new(&local.graph);
        assert!(solver.always_resolved_by(capture.point, capture.origin.expect("caller-local cell"),
            &HashSet::new(), Some(&local.authored_null_values)));
        assert!(capture.authored_null);
        assert!(closed.analysis.returns[&(caller, 0)].is_empty());
    }

    #[test]
    fn writing_a_captured_cell_after_freezing_the_call_result_cannot_change_that_result() {
        use super::super::ownership_analysis::{derive_from_roots, BodyDerivation};
        let (prepared, root) = prepare(r#"
*u8(*u8) inspect = fn(input) {
    *u8 current = input;
    *u8() read = fn { current };
    unit() replace = fn { current = input; };
    current = null;
    *u8 before = read();
    replace();
    before
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let closed = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None)
            .expect("two actual lexical calls in one activation");
        let BodyDerivation::Observed { local, observed, .. } = &closed.analysis.bodies[&caller]
            else { panic!("expected caller"); };
        let frozen = observed.captured_call_values.iter().find(|capture|
            local.calls.iter().enumerate().any(|(index, other)| index != capture.invocation
                && local.topology().reachable_avoiding(capture.point, other.point, &[])
                && !local.topology().reachable_avoiding(other.point, capture.point, &[])))
            .expect("the first call reads before the other call can write");
        assert!(frozen.authored_null);
        assert!(closed.analysis.returns[&(caller, 0)].is_empty());
    }

    #[test]
    fn another_invoked_descriptor_keeps_captured_null_substitution_open() {
        use super::super::ownership_analysis::{derive_from_roots, BodyDerivation};
        let (prepared, root) = prepare(r#"
*u8(*u8) inspect = fn(input) {
    *u8 current = input;
    *u8() read = fn { current };
    unit() replace = fn { current = input; };
    current = null;
    replace();
    read()
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let closed = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None)
            .expect("prepared lexical invocations");
        let BodyDerivation::Observed { observed, .. } = &closed.analysis.bodies[&caller]
            else { panic!("expected caller"); };
        assert!(observed.captured_call_values.iter().any(|capture| capture.possible_loans.is_empty()));
        assert!(observed.captured_call_values.iter().all(|capture| !capture.authored_null));
        assert!(!closed.analysis.returns[&(caller, 0)].is_empty());
    }

    #[test]
    fn explicit_cell_reset_after_a_sibling_write_replaces_its_effect_at_the_reader() {
        use super::super::ownership_analysis::{derive_from_roots, BodyDerivation};
        let (prepared, root) = prepare(r#"
*u8(*u8) inspect = fn(input) {
    *u8 current = input;
    unit() replace = fn { current = input; };
    *u8() read = fn { current };
    replace();
    current = null;
    read()
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let closed = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None).unwrap();
        let BodyDerivation::Observed { local, observed, .. } = &closed.analysis.bodies[&caller]
            else { panic!("expected caller"); };
        let [port] = local.call_loans.as_slice() else { panic!("one reader result"); };
        let capture = observed.captured_call_values.iter().find(|row| row.invocation == port.invocation)
            .expect("current captured by reader");
        assert!(capture.possible_loans.is_empty() && capture.possible_grants.is_empty());
        assert!(capture.authored_null);
        assert!(closed.analysis.returns[&(caller, 0)].is_empty());
    }

    #[test]
    fn a_possible_reset_a_different_slot_or_a_copy_does_not_erase_a_capture_writer() {
        use super::super::ownership_analysis::{derive_from_roots, BodyDerivation};
        for intervening in [
            "if (input != null) { current = null; };",
            "*u8 other = input; other = null; other != null;",
            "current = current;",
        ] {
            let source = format!(r#"
*u8(*u8) inspect = fn(input) {{
    *u8 current = input;
    unit() replace = fn {{ current = input; }};
    *u8() read = fn {{ current }};
    current = null;
    replace();
    {intervening}
    read()
}};
"#);
            let (prepared, root) = prepare(&source);
            let caller = Context::validated(&root, None).unwrap();
            let closed = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None).unwrap();
            let BodyDerivation::Observed { local, observed, .. } = &closed.analysis.bodies[&caller]
                else { panic!("expected caller: {intervening}"); };
            let [port] = local.call_loans.as_slice() else { panic!("one reader result"); };
            let capture = observed.captured_call_values.iter().find(|row| row.invocation == port.invocation).unwrap();
            // Ignoring the writer, local origins alone see an authored null.
            let origin = capture.origin.expect("same local cell");
            assert!(Origins::new(&local.graph).always_resolved_by(capture.point, origin,
                &HashSet::new(), Some(&local.authored_null_values)), "{intervening}");
            assert!(!capture.authored_null, "{intervening}");
            assert!(!closed.analysis.returns[&(caller, 0)].is_empty(), "{intervening}");
        }
    }

    #[test]
    fn a_prior_conditional_capture_write_cannot_leave_just_the_old_formal_in_return_summaries() {
        use super::super::{ownership_analysis::derive_from_roots, ownership_summaries::SummarySource};
        let (prepared, root) = prepare(r#"
*u8(*u8, *u8, bool) inspect = fn(first, second, choose) {
    *u8 current = first;
    unit() replace = fn { current = second; };
    *u8() read = fn { current };
    if (choose) { replace(); };
    read()
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let closed = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None).unwrap();
        let output = (caller, 0);
        for sources in [&closed.analysis.returns[&output], &closed.analysis.returned_grants.scalar[&output]] {
            assert!(sources.contains(&SummarySource::Formal(0)), "retain the unchanged path: {sources:?}");
            assert!(sources.iter().any(|source| matches!(source, SummarySource::PendingInvocation(_)))
                || [0, 1].iter().all(|index| sources.contains(&SummarySource::Formal(*index))),
                "expected both possibilities or an explicit open invocation, got {sources:?}");
        }
    }

    #[test]
    fn return_capture_uncertainty_applies_to_the_selected_cell_and_time_only() {
        use super::super::{ownership_analysis::derive_from_roots, ownership_summaries::SummarySource};
        for (body, formal) in [
            ("unit() replace = fn { current = second; }; *u8() read = fn { current }; *u8 before = read(); replace(); before", 0),
            ("unit() peek = fn { current != null; }; *u8() read = fn { current }; peek(); second != null; read()", 0),
            ("unit() replace = fn { current = second; }; *u8(*u8) inspect_cell = fn(other) { current != null; other }; replace(); inspect_cell(second)", 1),
        ] {
            let source = format!("*u8(*u8, *u8) inspect = fn(first, second) {{ *u8 current = first; {body} }};");
            let (prepared, root) = prepare(&source);
            let caller = Context::validated(&root, None).unwrap();
            let closed = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None).unwrap();
            let output = (caller, 0);
            let expected = BTreeSet::from([SummarySource::Formal(formal)]);
            assert_eq!(closed.analysis.returns[&output], expected, "{body}");
            assert_eq!(closed.analysis.returned_grants.scalar[&output], expected, "{body}");
        }
    }

    #[test]
    fn reading_a_possibly_replaced_capture_keeps_the_alternative_at_the_actual_read() {
        use super::super::{ownership_analysis::{derive_from_roots, OriginPort},
            ownership_effects::{Effect, EffectSource}};
        for (calls, changed_before_read) in [
            ("if (choose) { replace(); }; read()", true),
            ("u8 before = read(); if (choose) { replace(); }; before", false),
        ] {
            let source = format!(r#"
u8(*u8, *u8, bool) inspect = fn(first, second, choose) {{
    *u8 current = first;
    unit() replace = fn {{ current = second; }};
    u8() read = fn {{ *current }};
    {calls}
}};
"#);
            let (prepared, root) = prepare(&source);
            let caller = Context::validated(&root, None).unwrap();
            let closed = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None).unwrap();
            let analysis = closed.analysis;
            let calls = analysis.invocation_effects(&caller);
            // Reassigning the reference cell is not a read of its referent.
            let reads: Vec<_> = calls.iter().filter(|row| row.referents.iter()
                .any(|(mode, _)| *mode == ReferentIntent::Read)).collect();
            let [read] = reads.as_slice() else { panic!("expected one actual reading invocation: {calls:?}"); };
            let formal = |position| (ReferentIntent::Read, Some(OriginPort::Formal { position, path: Vec::new() }));
            assert!(read.referents.contains(&formal(0)), "unchanged path: {read:?}");
            assert_eq!(read.referents.contains(&(ReferentIntent::Read, None)) || read.referents.contains(&formal(1)),
                changed_before_read, "caller-local read: {read:?}");
            let body = &analysis.referent_effects.bodies[&caller];
            let reads = |referent| body.contains(&Effect { mode: ReferentIntent::Read, referent });
            assert!(reads(EffectSource::Formal { position: 0, suffix: Vec::new() }));
            assert_eq!(reads(EffectSource::Open) || reads(EffectSource::Formal { position: 1, suffix: Vec::new() }),
                changed_before_read, "exported read: {body:?}");
        }
    }

    #[test]
    fn a_sibling_that_can_write_on_one_incoming_path_keeps_the_capture_open() {
        use super::super::ownership_analysis::{derive_from_roots, BodyDerivation};
        let (prepared, root) = prepare(r#"
*u8(*u8, bool) inspect = fn(input, choose) {
    *u8 current = input;
    *u8() read = fn { current };
    unit() replace = fn { current = input; };
    current = null;
    if (choose) { replace(); };
    read()
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let closed = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None)
            .expect("conditional writer and unconditional reader");
        let BodyDerivation::Observed { local, observed, .. } = &closed.analysis.bodies[&caller]
            else { panic!("expected caller"); };
        let [read_result] = local.call_loans.as_slice() else { panic!("only the reader returns a reference"); };
        let read = observed.captured_call_values.iter().find(|capture| capture.invocation == read_result.invocation)
            .expect("the reader captured its own current cell");
        assert!(read.possible_loans.is_empty() && !read.authored_null);
        assert!(!closed.analysis.returns[&(caller, 0)].is_empty());
    }

    #[test]
    fn nullable_call_result_keeps_its_receipt_separate_from_its_address() {
        use super::super::ownership_analysis::{derive_from_roots, BodyDerivation, ReleaseGuard};
        use super::super::ownership_resources::Placement;
        let (prepared, root) = prepare(r#"
struct Packet { u8 value; }
*Packet() make = fn {
    Packet packet =? { .value = 7; };
    &packet
};
u8() inspect = fn {
    *Packet result = make();
    if (result == null) { 0 } else { 1 }
};
"#);
        let caller = Context::validated(&root, None).expect("prepared caller");
        let plan = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None)
            .expect("closed ordinary call");
        let BodyDerivation::Observed { local, .. } = &plan.analysis.bodies[&caller] else { panic!("typed caller"); };
        let selected = &local.calls[0].invocation;
        let crate::SemanticInvocationTarget::Instance(instance) = &selected.call.target else { panic!("selected callee"); };
        let callee = Context::validated(&SemanticExecutionAddress::Callable(instance.template.clone()), None)
            .expect("prepared callee");
        let BodyDerivation::Observed { local: producing, .. } = &plan.analysis.bodies[&callee]
            else { panic!("typed producer"); };
        let materialization = producing.bindings[0].success_edge.expect("real materialization edge");
        let bound = plan.analysis.standard_returned_reference_boundary(&caller, selected.selection, 0,
            Placement { receiver: 0, materialization }).expect("matching optional owner receipt");
        assert!(!bound.owner_handoff.owns_on_all_normal_returns);
        let [release] = bound.receiving_releases.as_slice() else { panic!("one lexical cleanup"); };
        assert_eq!(release.holder, bound.receiving_binding);
        assert_eq!(release.allocation, bound.receiving_backing);
        assert_eq!(release.guard, ReleaseGuard::ReturnedOwner { executed: selected.execution, output: 0 });
    }

    #[test]
    fn unused_return_lane_retires_the_optional_owner_without_installing_a_binding() {
        use super::super::ownership_analysis::{derive_from_roots, BodyDerivation, ReleaseGuard, ResourcePort};
        use super::super::ownership_resources::Placement;
        let (prepared, root) = prepare(r#"
struct Packet { u8 value; }
(u8, *Packet)() make = fn {
    Packet packet =? { .value = 7; };
    1, &packet
};
u8() inspect = fn {
    u8 result = make();
    result
};
"#);
        let caller = Context::validated(&root, None).expect("prepared caller");
        let plan = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None)
            .expect("closed ordinary call");
        let BodyDerivation::Observed { local, .. } = &plan.analysis.bodies[&caller] else { panic!("typed caller"); };
        let selected = &local.calls[0].invocation;
        let crate::SemanticInvocationTarget::Instance(instance) = &selected.call.target else { panic!("selected callee"); };
        let callee = Context::validated(&SemanticExecutionAddress::Callable(instance.template.clone()), None)
            .expect("prepared callee");
        let BodyDerivation::Observed { local: producing, .. } = &plan.analysis.bodies[&callee]
            else { panic!("typed producer"); };
        let materialization = producing.bindings[0].success_edge.expect("real materialization edge");
        let result = plan.analysis.standard_discarded_returned_reference(&caller, selected.selection, 1,
            Placement { receiver: 0, materialization }).expect("exact discarded return receipt");
        let [release] = result.caller_releases.as_slice() else { panic!("one release of the unused lane"); };
        assert_eq!(release.holder, ResourcePort::ReturnedBacking { executed: selected.execution, output: 1 });
        assert_eq!(release.guard, ReleaseGuard::ReturnedOwner { executed: selected.execution, output: 1 });
    }

    #[test]
    fn discarded_projected_backing_is_authorized_at_one_prepared_edge() {
        use super::super::ownership_analysis::{derive_from_roots, edge_anchor, BodyDerivation};
        use super::super::ownership_emission::{LocalPlacement, LocalStoragePlan, OwnerResultPlacement, OwnerResultPresence};
        let (prepared, root) = prepare(r#"
struct Packet { u8 first; u32 payload; }
(u8, *u32)() make = fn {
    Packet packet = { .first = 3; .payload = 7; };
    1, &packet.payload
};
u8() inspect = fn {
    u8 result = make();
    result
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let closed = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None)
            .expect("closed ordinary producer");
        let plan = &closed.analysis;
        let BodyDerivation::Observed { local: consumer, .. } = &plan.bodies[&caller]
            else { panic!("observed consumer"); };
        let selected = &consumer.calls[0].invocation;
        let callee = plan.unique_observed_callee(&caller, 0).unwrap();
        let BodyDerivation::Observed { local: producer, .. } = &plan.bodies[&callee]
            else { panic!("observed producer"); };
        let [birth] = producer.topology().outgoing(producer.bindings[0].install) else { panic!("exact installation"); };
        let abi = plan.owner_result_abi(&callee, &[OwnerResultPlacement {
            output: 1,
            allocation: LocalStoragePlan { receiver: producer.resource_ports().bindings[0].clone(),
                placement: LocalPlacement::Owned(edge_anchor(producer, *birth).unwrap()) },
        }]).expect("one real receipt for the unused checked projection");
        let discard = plan.projected_discard_emission_plan(&caller, selected.selection, 1, &abi).unwrap();
        let bound = discard.bind(&prepared, &caller).unwrap();
        let [release] = bound.effects.caller_releases.as_slice() else { panic!("one release of the unused backing"); };
        let authorization = discard.single_release_edge().unwrap();
        assert_eq!(authorization.bind(&prepared, &root, None, selected.execution, release.edge),
            Some((1, OwnerResultPresence::OnEveryNormalReturn)));
        assert!(authorization.bind(&prepared, &root, None, selected.selection, release.edge).is_none());
        let other = prepare("u8() inspect = fn { 1 };").0;
        assert!(authorization.bind(&other, &root, None, selected.execution, release.edge).is_none());
    }

    #[test]
    fn returning_a_field_keeps_the_outer_backing_distinct_from_the_result_address() {
        use super::super::ownership_analysis::{derive, local_reference_owner_handoff, BodyDerivation, ReleaseGuard};
        use super::super::ownership_resources::Placement;
        use super::super::ownership_subplaces::Segment;
        let (prepared, root) = prepare(r#"
struct Packet { u8 prefix; u32 payload; }
*u32() inspect = fn {
    Packet packet = { .prefix = 3; .payload = 7; };
    &packet.payload
};
"#);
        let context = Context::validated(&root, None).expect("prepared root");
        let analysis = derive(&prepared, [context.clone()], |_, _| IndexRelation::Unknown);
        let BodyDerivation::Observed { local, observed, .. } = &analysis.bodies[&context] else { panic!("typed owner"); };
        let installed = local.bindings[0].install;
        let [materialization] = local.topology().outgoing(installed) else { panic!("known installation edge"); };
        let result = local_reference_owner_handoff(local, observed,
            Placement { receiver: 0, materialization: *materialization }, 0)
            .expect("exact projected address and parent receipt");
        assert!(result.requires_original_base());
        let base = result.original_backing.as_ref().expect("parent placement is carried");
        assert_eq!(base.resource, result.returned_owner[0].allocation);
        assert_eq!(base.ty, local.bindings[0].ty);
        assert_ne!(base.acquired, result.returned_owner[0].edge);
        let [address] = result.returned_addresses.as_slice() else { panic!("one projected address"); };
        assert_eq!(address.storage_root(), Some(&local.bindings[0].storage));
        assert!(matches!(address.suffix(), [Segment::Field { name, .. }] if name == "payload"));
        assert_eq!(result.returned_owner[0].guard, ReleaseGuard::ProvenLive);
        use super::super::ownership_emission::{LocalPlacement, LocalStoragePlan, OwnerResultPlacement, OwnerResultSlot};
        let abi = analysis.owner_result_abi(&context, &[OwnerResultPlacement {
            output: 0,
            allocation: LocalStoragePlan {
                receiver: base.resource.clone(), placement: LocalPlacement::Owned(base.acquired),
            },
        }]).unwrap();
        assert_eq!(abi.output_slot(&prepared, &context, 0), Ok(OwnerResultSlot::Projected));
        let site = abi.projected_owner_site(&prepared, &context, 0).unwrap();
        let point = local.point_anchors[installed.0];
        assert!(site.matches(&prepared, &root, None, point, 0));
        assert!(!site.matches(&prepared, &root, None, point, 1));
        let other = prepare("u8() inspect = fn { 3 };").0;
        assert!(!site.matches(&other, &root, None, point, 0));
    }

    #[test]
    fn conditional_projected_return_transfers_one_backing_for_either_field() {
        use super::super::ownership_analysis::{derive, local_reference_owner_handoff, BodyDerivation};
        use super::super::ownership_resources::Placement;
        let (prepared, root) = prepare(r#"
struct Packet { u32 first; u32 second; }
*u32(bool) inspect = fn(choose) {
    Packet packet = { .first = 7; .second = 11; };
    if (choose) { &packet.first } else { &packet.second }
};
"#);
        let context = Context::validated(&root, None).unwrap();
        let analysis = derive(&prepared, [context.clone()], |_, _| IndexRelation::Unknown);
        let BodyDerivation::Observed { local, observed, .. } = &analysis.bodies[&context]
            else { panic!("typed owner"); };
        let [materialization] = local.topology().outgoing(local.bindings[0].install)
            else { panic!("one materialization edge"); };
        let result = local_reference_owner_handoff(local, observed,
            Placement { receiver: 0, materialization: *materialization }, 0)
            .expect("every reachable result retains the same backing");
        assert!(result.owns_on_all_normal_returns);
        assert_eq!(result.returned_addresses.len(), 2);
        assert!(result.requires_original_base());
        let original = result.original_backing.as_ref().unwrap();
        assert!(result.returned_owner.iter().all(|row| row.allocation == original.resource));
    }

    #[test]
    fn two_checked_result_lanes_share_one_original_owner_obligation() {
        use super::super::ownership_analysis::{derive, BodyDerivation, OpenReleaseSchedule};
        use super::super::ownership_emission::{LocalPlacement, LocalStoragePlan, OwnerResultPlacement};
        let (prepared, root) = prepare(r#"
struct Packet { u32 first; u32 second; }
(*u32, *u32)() inspect = fn {
    Packet packet = { .first = 7; .second = 11; };
    &packet.first, &packet.second
};
"#);
        let context = Context::validated(&root, None).unwrap();
        let analysis = derive(&prepared, [context.clone()], |_, _| IndexRelation::Unknown);
        let BodyDerivation::Observed { local, .. } = &analysis.bodies[&context]
            else { panic!("typed owner"); };
        let [materialization] = local.topology().outgoing(local.bindings[0].install)
            else { panic!("one materialization edge"); };
        let materialization = super::super::ownership_analysis::edge_anchor(local, *materialization).unwrap();
        let abi = analysis.owner_result_abi(&context, &[OwnerResultPlacement {
            output: 1,
            allocation: LocalStoragePlan {
                receiver: local.resource_ports().bindings[0].clone(),
                placement: LocalPlacement::Owned(materialization),
            },
        }]).expect("one proof for both aliases");
        let lanes = abi.bind(&prepared, &context).unwrap();
        assert!(std::sync::Arc::ptr_eq(&lanes[&0], &lanes[&1]));
        assert_eq!(lanes[&0].returned_alias_outputs, [0, 1]);
        assert_eq!(lanes[&0].returned_owner.len(), 1);
        assert_eq!(lanes[&0].returned_owner[0].output, 0);
        assert_eq!(abi.output_slot(&prepared, &context, 1),
            Err(OpenReleaseSchedule::SharedReturnedBacking { outputs: vec![0, 1] }));
        use super::super::ownership_emission::OwnerResultSlot;
        assert_eq!(abi.grouped_output_slot(&prepared, &context, 0), Ok(OwnerResultSlot::Projected));
        assert_eq!(abi.grouped_output_slot(&prepared, &context, 1),
            Ok(OwnerResultSlot::SharedAlias { owner_output: 0 }));
    }

    #[test]
    fn shared_nullable_outputs_preserve_one_materialization_receipt() {
        use super::super::ownership_analysis::{derive, local_reference_owner_handoff, BodyDerivation, ReleaseGuard};
        use super::super::ownership_resources::Placement;
        let (prepared, root) = prepare(r#"
struct Packet { u8 payload; }
(*Packet, *Packet)() inspect = fn {
    Packet packet =? { .payload = 7; };
    &packet, &packet
};
"#);
        let context = Context::validated(&root, None).unwrap();
        let analysis = derive(&prepared, [context.clone()], |_, _| IndexRelation::Unknown);
        let BodyDerivation::Observed { local, observed, .. } = &analysis.bodies[&context]
            else { panic!("typed producer"); };
        let materialization = local.bindings[0].success_edge.expect("actual materialization branch");
        let result = local_reference_owner_handoff(local, observed, Placement { receiver: 0, materialization }, 1)
            .expect("two aliases refer to the same fallible binding");
        assert!(!result.owns_on_all_normal_returns);
        assert_eq!(result.returned_alias_outputs, [0, 1]);
        let [action] = result.returned_owner.as_slice() else { panic!("one publication"); };
        assert!(matches!(action.guard, ReleaseGuard::MaterializedAt(_)));
        assert_eq!(action.output, 0);
    }

    #[test]
    fn keeping_one_of_two_result_aliases_retires_the_shared_backing_once() {
        use super::super::ownership_analysis::{derive_from_roots, BodyDerivation};
        use super::super::ownership_emission::{LocalPlacement, LocalStoragePlan, OwnerResultPlacement};
        let (prepared, root) = prepare(r#"
struct Packet { u8 first; u8 second; }
(*u8, *u8)() make = fn {
    Packet packet = { .first = 7; .second = 11; };
    &packet.first, &packet.second
};
u8() inspect = fn {
    *u8 kept = make();
    if (kept == null) { 0 } else { 1 }
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let prepared_owner = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None)
            .expect("closed call");
        let plan = &prepared_owner.analysis;
        let BodyDerivation::Observed { local: receiver, .. } = &plan.bodies[&caller]
            else { panic!("typed consumer"); };
        let callee = plan.unique_observed_callee(&caller, 0).unwrap();
        let BodyDerivation::Observed { local, .. } = &plan.bodies[&callee]
            else { panic!("typed producer"); };
        let [birth] = local.topology().outgoing(local.bindings[0].install) else { panic!("one acquisition"); };
        let abi = plan.owner_result_abi(&callee, &[OwnerResultPlacement {
            output: 0,
            allocation: LocalStoragePlan {
                receiver: local.resource_ports().bindings[0].clone(),
                placement: LocalPlacement::Owned(super::super::ownership_analysis::edge_anchor(local, *birth).unwrap()),
            },
        }]).expect("one producer receipt");
        let selected = receiver.calls[0].invocation.selection;
        let retained = plan.projected_retained_emission_plan(&caller, selected, 0, &abi)
            .expect("the sibling lane was discarded at the call");
        let exact = retained.bind(&prepared, &caller).unwrap();
        assert_eq!(exact.owner_lane, 0);
        assert_eq!(exact.presence, super::super::ownership_emission::OwnerResultPresence::OnEveryNormalReturn);
        let retained_receivers = retained.retained_receivers();
        assert_eq!(retained_receivers.installed_receiver_count(), 1);
        let super::super::ownership_analysis::ResourcePort::Binding { installed, receiver, .. } =
            exact.effects.receiving_binding else { panic!("prepared receiver"); };
        assert_eq!(retained_receivers.bind_receiver(&prepared, &root, None,
            exact.effects.executed, installed, receiver), Some((0, 0, exact.presence)));
        assert!(retained_receivers.bind_receiver(&prepared, &root, None,
            exact.effects.executed, installed, receiver + 1).is_none());
        assert_eq!(exact.effects.receiving_releases.len(), 1);
        assert_eq!(exact.effects.owner_handoff.returned_alias_outputs, [0, 1]);
        assert!(plan.projected_discard_emission_plan(&caller, selected, 1, &abi).is_err());
    }

    #[test]
    fn retaining_both_aliases_uses_one_common_release_endpoint() {
        use super::super::ownership_analysis::{derive_from_roots, BodyDerivation};
        use super::super::ownership_emission::{LocalPlacement, LocalStoragePlan, OwnerResultPlacement};
        let (prepared, root) = prepare(r#"
struct Packet { u32 first; u32 second; }
(*u32, *u32)() make = fn {
    Packet packet = { .first = 7; .second = 11; };
    &packet.first, &packet.second
};
u8() inspect = fn {
    *u32 first, *u32 second = make();
    if (first == null || second == null) { 0 } else { 1 }
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let prepared_owner = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None)
            .expect("closed call");
        let plan = &prepared_owner.analysis;
        let BodyDerivation::Observed { local: receiver, .. } = &plan.bodies[&caller]
            else { panic!("typed consumer"); };
        let callee = plan.unique_observed_callee(&caller, 0).unwrap();
        let BodyDerivation::Observed { local, .. } = &plan.bodies[&callee]
            else { panic!("typed producer"); };
        let [birth] = local.topology().outgoing(local.bindings[0].install) else { panic!("one acquisition"); };
        let abi = plan.owner_result_abi(&callee, &[OwnerResultPlacement {
            output: 0,
            allocation: LocalStoragePlan {
                receiver: local.resource_ports().bindings[0].clone(),
                placement: LocalPlacement::Owned(super::super::ownership_analysis::edge_anchor(local, *birth).unwrap()),
            },
        }]).expect("one producer receipt");
        let selected = receiver.calls[0].invocation.selection;
        let group = plan.returned_reference_from_abi(&caller, selected, 0, &abi)
            .expect("two bound aliases have a common endpoint");
        assert_eq!(group.retained_aliases.len(), 2);
        assert_eq!(group.receiving_releases.len(), 1);
        assert_eq!(group.receiving_releases[0].holder, group.retained_aliases[0].1);
        let retained = plan.projected_retained_emission_plan(&caller, selected, 0, &abi).unwrap();
        let site = retained.retained_receivers();
        let leave = group.receiving_releases[0].edge.to;
        assert_eq!(site.normal_scope_retirement(&prepared, &root, None,
            group.executed, leave, 0),
            Some(super::super::ownership_emission::OwnerResultPresence::OnEveryNormalReturn));
        assert!(site.normal_scope_retirement(&prepared, &root, None,
            group.executed, group.receiving_releases[0].edge.from, 0).is_none());
        assert!(plan.returned_reference_from_abi(&caller, selected, 1, &abi).is_err());
    }

    #[test]
    fn imported_projected_backing_can_discharge_at_its_authored_checked_free() {
        use super::super::ownership_analysis::{derive_from_roots, BodyDerivation, ReleaseGuard};
        let (prepared, root) = prepare(r#"
struct Packet { u32 first; u32 second; }
*u32() make = fn {
    Packet packet = { .first = 3; .second = 7; };
    &packet.second
};
u8() inspect = fn {
    *u32 value = make();
    unsafe { core.free(value); };
    1
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let derived = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None).unwrap();
        let Some(BodyDerivation::Observed { local, observed, .. }) = derived.analysis.bodies.get(&caller) else {
            panic!("missing the prepared caller");
        };
        let (index, invocation) = local.calls.iter().enumerate().find(|(_, call)|
            !matches!(call.invocation.call.target, super::super::SemanticInvocationTarget::Core(_))).unwrap();
        let callee = derived.analysis.unique_observed_callee(&caller, index).unwrap();
        let abi = derived.analysis.owner_result_abi_for_direct_local_return(&callee, 0).unwrap();
        let boundary = derived.analysis.returned_reference_from_abi(&caller, invocation.invocation.selection, 0, &abi)
            .unwrap_or_else(|why| panic!("expected explicit release of the exact receipt: {why:?}"));
        let [authored] = boundary.authored_edges.as_slice() else { panic!("one authored free, not the lexical expiry"); };
        let released = boundary.receiving_releases.iter().find(|row| &row.edge == authored).unwrap();
        let (event, _) = observed.resources.iter().find(|(event, _)|
            matches!(event.intent, super::super::ownership_prepare::ResourceIntent::ReleaseChecked { .. })).unwrap();
        assert_eq!(released.edge.from, local.point_anchors[event.point.0]);
        assert_eq!(released.guard, ReleaseGuard::ProvenLive);
        assert_eq!(boundary.receiving_releases.len(), 1);
    }

    #[test]
    fn receipt_survives_independent_standard_primitive_array_release() {
        use super::super::ownership_analysis::derive_from_roots;
        use super::super::ownership_emission::ProjectedInvocationUse;
        let (prepared, root) = prepare(r#"
struct Packet { u8 pad; u8 byte; }
*u8() make = fn {
    Packet packet = { .pad = 1; .byte = 7; };
    &packet.byte
};
u8() inspect = fn {
    *u8 value = make();
    u8[] scratch = [2, 3];
    unsafe { core.free(&scratch); };
    if (value == null) { 0 } else { *value }
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let derived = derive_from_roots(&prepared, [caller], |_, _| IndexRelation::Unknown, |_, _| None).unwrap();
        let inventory = derived.analysis.projected_transport_inventory();
        let mut routes = inventory.invocations.values();
        assert!(matches!(routes.next(), Some(Ok(ProjectedInvocationUse::Retain(_)))));
        assert!(routes.next().is_none());
    }

    #[test]
    fn ordinary_value_provider_does_not_enter_the_projected_owner_inventory() {
        use super::super::ownership_analysis::derive_from_roots;
        let (prepared, root) = prepare(r#"
struct Packet { u8 left; u8 right; }
*u8() make = fn {
    Packet packet = { .left = 2; .right = 7; };
    &packet.right
};
u8() plain = fn { 5 };
u8() inspect = fn {
    *u8 value = make();
    u8 other = plain();
    if (value == null) { other } else { *value }
};
"#);
        let context = Context::validated(&root, None).unwrap();
        let closure = derive_from_roots(&prepared, [context], |_, _| IndexRelation::Unknown, |_, _| None).unwrap();
        let inventory = closure.analysis.projected_transport_inventory();
        assert!(inventory.opaque_providers.is_empty());
        assert_eq!(inventory.producers.len(), 1);
        assert_eq!(inventory.invocations.len(), 1);
        assert!(inventory.invocations.values().next().unwrap().is_ok());
    }

    #[test]
    fn distinct_prepared_callers_share_one_owner_layout_but_not_one_use_plan() {
        use super::super::ownership_analysis::derive_from_roots;
        use super::super::ownership_emission::ProjectedInvocationUse;
        let (prepared, root) = prepare(r#"
struct Packet { u32 first; u32 second; }
(u8, *u32)() make = fn {
    Packet packet = { .first = 3; .second = 7; };
    1, &packet.second
};
u8() inspect = fn {
    u8 value = make();
    value
};
u8() probe = fn {
    u8 tag, *u32 value = make();
    if (value == null) { 0 } else { tag }
};
"#);
        let other = prepared.project().modules[0].items.iter().position(|item|
            matches!(item, crate::ScalarItem::Function(function) if function.name == "probe")).unwrap();
        let other = SemanticExecutionAddress::Callable(prepared.bind_emission_template(0, other, None).unwrap());
        let caller = Context::validated(&root, None).unwrap();
        let probe = Context::validated(&other, None).unwrap();
        let closed = derive_from_roots(&prepared, [caller.clone(), probe.clone()],
            |_, _| IndexRelation::Unknown, |_, _| None).unwrap();
        let inventory = closed.analysis.projected_transport_inventory();
        assert_eq!(inventory.producers.len(), 1);
        assert!(inventory.opaque_providers.is_empty());
        let (discard, retain) = inventory.invocations.iter().fold((None, None), |(discard, retain), (key, plan)| {
            match plan.as_ref().unwrap() {
                ProjectedInvocationUse::Discard(plan) if key.0 == caller =>
                    (Some(plan.bind(&prepared, &caller).unwrap()), retain),
                ProjectedInvocationUse::Retain(plan) if key.0 == probe =>
                    (discard, Some(plan.bind(&prepared, &probe).unwrap())),
                _ => panic!("unexpected prepared call"),
            }
        });
        let (discard, retain) = (discard.unwrap(), retain.unwrap());
        assert!(std::sync::Arc::ptr_eq(&discard.effects.owner_handoff, &retain.effects.owner_handoff));
        assert_eq!(discard.owner_lane, 1);
        assert_eq!(retain.owner_lane, 1);
    }

    #[test]
    fn direct_relay_preserves_the_same_projected_backing_group() {
        use super::super::ownership_analysis::{derive_from_roots, BodyDerivation};
        use super::super::ownership_emission::OwnerResultPresence;
        let (prepared, root) = prepare(r#"
struct Packet { u32 data; u32 detail; }
(*u32,*u32)() make = fn {
    Packet packet = { .data = 3; .detail = 7; };
    &packet.data, &packet.detail
};
(*u32,*u32)() inspect = fn { make() };
"#);
        let caller = Context::validated(&root, None).unwrap();
        let closed = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None)
            .expect("one direct prepared relay");
        let plan = &closed.analysis;
        let BodyDerivation::Observed { local, .. } = &plan.bodies[&caller]
            else { panic!("observed relay"); };
        let [call] = local.calls.as_slice() else { panic!("one call selected"); };
        let callee = plan.unique_observed_callee(&caller, 0).unwrap();
        let abi = plan.owner_result_abi_for_direct_local_returns(&callee, [0, 1]).unwrap();
        let release = plan.projected_direct_relay(&caller, call.invocation.selection, 1, &abi).unwrap();
        let bound = release.bind(&prepared, &caller).unwrap();
        assert_eq!(bound.executed, call.invocation.execution);
        assert_eq!(bound.from_owner_lane, 0);
        assert_eq!(bound.to_owner_lane, 0);
        assert_eq!(bound.presence, OwnerResultPresence::OnEveryNormalReturn);
        assert_eq!(bound.lanes, [(0, 0), (1, 1)]);
    }

    #[test]
    fn relay_does_not_require_an_empty_prefix_before_the_receipt_exists() {
        use super::super::ownership_analysis::derive_from_roots;
        use super::super::ownership_emission::ProjectedInvocationUse;
        let (prepared, root) = prepare(r#"
struct Packet { u8 first; u8 second; }
*u8(u8) make = fn(value) {
    Packet packet = { .first = 3; .second = value; };
    &packet.second
};
u8() supplied = fn { 7 };
*u8() inspect = fn {
    u8 value = supplied();
    make(value)
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let derived = derive_from_roots(&prepared, [caller], |_, _| IndexRelation::Unknown, |_, _| None).unwrap();
        let inventory = derived.analysis.projected_transport_inventory();
        let mut cases = inventory.invocations.values();
        assert!(matches!(cases.next(), Some(Ok(ProjectedInvocationUse::Relay(_)))));
        assert!(cases.next().is_none());
    }

    #[test]
    fn locally_selected_callable_returns_its_backing_to_the_actual_caller() {
        use super::super::ownership_analysis::{derive_from_roots, BodyDerivation};
        let (prepared, root) = prepare(r#"
struct Packet { u32 payload; }
u8() inspect = fn {
    *Packet() make = fn {
        Packet packet = { .payload = 7; };
        &packet
    };
    *Packet result = make();
    if (result == null) { 0 } else { 1 }
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let derivation = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None)
            .expect("closed lexical call");
        let BodyDerivation::Observed { local, .. } = &derivation.analysis.bodies[&caller]
            else { panic!("typed caller"); };
        let call = &local.calls[0].invocation;
        let actual = derivation.analysis.unique_observed_callee(&caller, 0).expect("one lexical provider");
        assert!(matches!(actual.scope, SemanticExecutionAddress::Closure { .. }));
        let BodyDerivation::Observed { local: body, .. } = &derivation.analysis.bodies[&actual]
            else { panic!("typed producer"); };
        let [materialization] = body.topology().outgoing(body.bindings[0].install)
            else { panic!("one backing acquisition"); };
        use super::super::ownership_emission::{LocalPlacement, LocalStoragePlan, OwnerResultPlacement};
        let allocation = LocalStoragePlan {
            receiver: body.resource_ports().bindings[0].clone(),
            placement: LocalPlacement::Owned(super::super::ownership_analysis::edge_anchor(body, *materialization).unwrap()),
        };
        let abi = derivation.analysis.owner_result_abi(&actual, &[OwnerResultPlacement { output: 0, allocation }])
            .expect("ownership ABI of the producer");
        let transferred = derivation.analysis.returned_reference_from_abi(
            &caller, call.selection, 0, &abi,
        ).expect("actual closure returns its materialized backing");
        assert_eq!(transferred.callee, actual);
        assert!(abi.bind(&prepared, &caller).is_err());
        assert_eq!(abi.output_slot(&prepared, &actual, 0),
            Ok(super::super::ownership_emission::OwnerResultSlot::ExistingResult));
        assert!(std::sync::Arc::ptr_eq(&transferred.owner_handoff, &abi.bind(&prepared, &actual).unwrap()[&0]));
        assert!(transferred.owner_handoff.owns_on_all_normal_returns);
        assert_eq!(transferred.receiving_releases.len(), 1);
    }

    #[test]
    fn local_callable_projection_uses_the_exact_prepared_construction() {
        use super::super::ownership_analysis::{derive_from_roots, BodyDerivation};
        use super::super::ownership_emission::OwnerResultSlot;
        let (prepared, root) = prepare(r#"
struct Packet { u32 first; u32 second; }
u8() inspect = fn {
    *u32() make = fn {
        Packet packet = { .first = 3; .second = 7; };
        &packet.second
    };
    *u32 kept = make();
    if (kept == null) { 0 } else { 1 }
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let closed = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None)
            .expect("the authored lexical descriptor closes");
        let analysis = &closed.analysis;
        let BodyDerivation::Observed { local, .. } = &analysis.bodies[&caller]
            else { panic!("prepared outer callable"); };
        let callee = analysis.unique_observed_callee(&caller, 0).unwrap();
        let SemanticExecutionAddress::Closure { path, .. } = &callee.scope else { panic!("a lexical provider"); };
        let [site] = path.as_slice() else { panic!("one exact lexical construction"); };
        let item = prepared.project().modules[0].items.iter().position(|item|
            matches!(item, crate::ScalarItem::Function(function) if function.name == "inspect")).unwrap();
        let crate::ScalarItem::Function(function) = &prepared.project().modules[0].items[item] else { unreachable!(); };
        let build = crate::analyze_scalar_build(&prepared);
        let nodes = build.bind_original_project_body(0, item, function).unwrap();
        let [actual] = nodes.lexical_constructions() else { panic!("one bound lexical node"); };
        assert_eq!(nodes.semantic_closure_site(*actual), Some(*site));
        let producer = analysis.owner_result_abi_for_direct_local_return(&callee, 0).unwrap();
        assert_eq!(producer.output_slot(&prepared, &callee, 0), Ok(OwnerResultSlot::Projected));
        let received = analysis.projected_retained_emission_plan(&caller, local.calls[0].invocation.selection, 0, &producer).unwrap();
        assert_eq!(received.bind(&prepared, &caller).unwrap().effects.callee, callee);
    }

    #[test]
    fn returning_custom_storage_keeps_the_selected_individual_callback() {
        use super::super::ownership_analysis::{derive, local_reference_owner_handoff, BodyDerivation};
        use super::super::ownership_resources::Placement;
        let (prepared, root) = prepare(r#"
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Packet { u8 payload; }
*Packet() inspect = fn {
    Heap heap = {
        .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
        .free = fn(address) { unsafe { core.free(address, core.global_region()); } };
    };
    $heap Packet packet = { .payload = 7; };
    &packet
};
"#);
        let context = Context::validated(&root, None).expect("prepared root");
        let analysis = derive(&prepared, [context.clone()], |_, _| IndexRelation::Unknown);
        let BodyDerivation::Observed { local, observed, .. } = &analysis.bodies[&context]
            else { panic!("typed owner"); };
        let receiver = 1;
        let binding = &local.bindings[receiver];
        let [materialization] = local.topology().outgoing(binding.install)
            else { panic!("known installation edge"); };
        let result = local_reference_owner_handoff(local, observed,
            Placement { receiver, materialization: *materialization }, 0)
            .expect("exact individual allocator selection");
        let receipt = result.returned_allocator.as_ref().expect("custom owner has a captured callback");
        assert_eq!(receipt.owner, local.resource_ports().bindings[0]);
        assert_eq!(receipt.captured_callback.acquired, super::super::ownership_analysis::edge_anchor(local, *materialization).unwrap());
        assert_ne!(receipt.captured_callback.acquired, result.returned_owner[0].edge);
        assert!(!result.requires_original_base());
    }

    #[test]
    fn one_frozen_index_value_replaces_the_literal_search() {
        use super::super::ownership_analysis::{derive_with_exact_indices, BodyDerivation};
        let (prepared, root) = prepare(r#"
u8() inspect = fn {
    u8[3] values = [3, 4, 5];
    u64 index = 1;
    values[index] = 7;
    values[1]
};
"#);
        let context = Context::validated(&root, None).unwrap();
        let mut requests = Vec::new();
        let analysis = derive_with_exact_indices(&prepared, [context.clone()], |_, _| IndexRelation::Unknown,
            |actual, query| {
                assert_eq!(actual, &context);
                requests.push(query);
                Some(1.into())
            });
        let [request] = requests.as_slice() else { panic!("expected one captured-index request"); };
        assert_eq!(request.captured.0, SemanticFlowPoint::Leave(request.captured.1));
        let BodyDerivation::Observed { observed, .. } = &analysis.bodies[&context] else { panic!("typed body"); };
        assert!(observed.reachable_dynamic_writes.is_empty());
    }

    #[test]
    fn confined_scalar_address_uses_frame_backing_without_a_heap_receipt() {
        use super::super::ownership_analysis::{derive, BodyDerivation};
        use super::super::ownership_emission::{LocalPlacement, LocalStoragePlan, NamedDisposition};
        let (prepared, root) = prepare(r#"
u8() inspect = fn {
    u8 value = 5;
    *!u8 local = &!value;
    *local = 6;
    *local
};
"#);
        let context = Context::validated(&root, None).expect("prepared root");
        let analysis = derive(&prepared, [context.clone()], |_, _| IndexRelation::Unknown);
        let BodyDerivation::Observed { local, .. } = &analysis.bodies[&context] else { panic!("typed body"); };
        let receiver = &local.resource_ports().bindings[0];
        let plan = analysis.local_emission_plan(&context, &[LocalStoragePlan {
            receiver: receiver.clone(), placement: LocalPlacement::FrameSlot,
        }]).expect("address is confined to this activation");
        assert_eq!(plan.bind(&prepared, &context).unwrap().named_retirement(receiver), Ok(NamedDisposition::FrameSlot));
        let selected = analysis.prefer_nonallocating_storage(&context).unwrap();
        assert!(selected.contains(&super::super::ownership_emission::NonAllocatingPlacement::Prepared(
            LocalStoragePlan { receiver: receiver.clone(), placement: LocalPlacement::FrameSlot },
        )));
    }

    #[test]
    fn live_reborrow_keeps_its_original_storage_observable() {
        use super::super::ownership_analysis::{derive, BodyDerivation};
        use super::super::ownership_resources::ScalarPlacement;
        let (prepared, root) = prepare(r#"
u8() inspect = fn {
    u8 value = 7;
    *!u8 parent = &!value;
    *u8 reader = &(*parent);
    if (reader == null) { 0 } else { *reader }
};
"#);
        let context = Context::validated(&root, None).unwrap();
        let analysis = derive(&prepared, [context.clone()], |_, _| IndexRelation::Unknown);
        let BodyDerivation::Observed { local, observed, .. } = &analysis.bodies[&context] else { panic!("typed body"); };
        assert!(matches!(&local.bindings[0].ty, SemanticType::Primitive(_)));
        assert!(observed.reborrow_grants.values().any(|grants| !grants.is_empty()),
            "the graph contains the actual reborrow grant");
        assert_eq!(observed.scalar_placements[0], ScalarPlacement::NeedsStorageProof);
    }

    #[test]
    fn confined_fixed_array_element_address_uses_a_frame_slot() {
        use super::super::ownership_analysis::{derive, BodyDerivation};
        use super::super::ownership_emission::{LocalPlacement, LocalStoragePlan, NamedDisposition, NonAllocatingPlacement};
        let (prepared, root) = prepare(r#"
u8() inspect = fn {
    u8[3] values = [2, 7, 9];
    *u8 element = &values[1];
    if (element == null) { 0 } else { *element }
};
"#);
        let context = Context::validated(&root, None).unwrap();
        let analysis = derive(&prepared, [context.clone()], |_, _| IndexRelation::Unknown);
        let BodyDerivation::Observed { local, observed, .. } = &analysis.bodies[&context] else { panic!("typed body"); };
        let receiver = &local.resource_ports().bindings[0];
        assert!(matches!(&local.bindings[0].ty, SemanticType::Array { .. }));
        assert!(observed.unresolved_transfers.iter().all(|&index|
            local.transfers[index].commit != local.bindings[0].install),
            "fixed scalar construction must not invent a transferred backing");
        let selected = LocalStoragePlan { receiver: receiver.clone(), placement: LocalPlacement::FrameSlot };
        let plan = analysis.local_emission_plan(&context, &[selected.clone()]).expect("the indexed borrow stays in this frame");
        assert_eq!(plan.bind(&prepared, &context).unwrap().named_retirement(receiver), Ok(NamedDisposition::FrameSlot));
        assert!(analysis.prefer_nonallocating_storage(&context).unwrap().contains(&NonAllocatingPlacement::Prepared(selected)));
    }

    #[test]
    fn qualified_frame_never_claims_a_published_fixed_backing() {
        use super::super::ownership_analysis::{derive, BodyDerivation};
        let (prepared, root) = prepare(r#"
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
*u8() inspect = fn {
    Heap heap = {
        .alloc = fn(size, alignment) { unsafe { core.alloc(size, alignment, core.global_region()) } };
        .free = fn(address) { unsafe { core.free(address, core.global_region()); } };
    };
    $heap u8[3] values = [2, 7, 9];
    &values[1]
};
"#);
        let context = Context::validated(&root, None).unwrap();
        let analysis = derive(&prepared, [context.clone()], |_, _| IndexRelation::Unknown);
        let BodyDerivation::Observed { local, observed, .. } = &analysis.bodies[&context]
            else { panic!("typed qualified body"); };
        let index = local.bindings.iter().position(|site| site.allocator.is_some()
            && ownership_prepare::fixed_scalar_array(&site.ty)).expect("the qualified values");
        assert!(observed.call_ports.outputs.get(&0).is_some_and(|loans| !loans.is_empty()));
        assert!(!super::super::ownership_resources::frame::permits_frame(local, observed, index));
    }

    #[test]
    fn caller_selected_lanes_and_excess_results_have_separate_prepared_roles() {
        let (prepared, root) = prepare(r#"
(u8, u8)() pair = fn { 3, 4 };
u8() inspect = fn {
    u8 value = 0;
    value = pair();
    u8 previous = (value = pair());
    previous
};
"#);
        let mut queries = prepared.semantic_queries();
        let access = ownership_prepare::place_accesses(&mut queries, &root).expect("closed assignment facts");
        let [ordinary] = access.block_assignments.as_slice() else { panic!("one statement assignment"); };
        let [expression] = access.expression_assignments.as_slice() else { panic!("one nested assignment"); };
        let [(first, 0)] = ordinary.evaluations.outputs.as_slice() else { panic!("first selected lane"); };
        let [(second, 0)] = expression.replacements.as_slice() else { panic!("second selected lane"); };
        assert_ne!(first, second);
        assert_eq!(ordinary.evaluations.discarded_outputs, [(*first, 1)]);
        assert_eq!(expression.discarded, [(*second, 1)]);
    }

    #[test]
    fn standalone_call_discards_only_its_unpublished_lanes() {
        let (prepared, root) = prepare(r#"
(u8, u8)() pair = fn { 3, 4 };
u8() inspect = fn {
    pair();
    pair()
};
"#);
        let mut query = prepared.semantic_queries();
        let local = lower_local_origins(&mut query, &root).expect("prepared standalone call graph");
        let lane = |call: &DeferredInvocation| {
            let SemanticFlowPoint::Execute(SemanticNode::Expression(producer)) = call.invocation.execution
                else { panic!("expected call expression"); };
            local.transfers.iter().filter(|row| row.producer == producer
                && matches!(row.target, TransferTarget::DiscardedOutput { .. }))
                .map(|row| row.projection).collect::<Vec<_>>()
        };
        let [statement, result] = local.calls.as_slice() else { panic!("two calls"); };
        assert_eq!(lane(statement), [0, 1]);
        assert_eq!(lane(result), [1]);
    }

    #[test]
    fn build_inventory_does_not_invent_an_instantiation_for_a_generic_template() {
        use crate::scalar::{SemanticPrimitive, SemanticQuery};
        let (prepared, selected) = prepare(r#"
generic T;
T(T) identity = fn(value) { value };
u8() inspect = fn { 7 };
"#);
        let base = super::super::ownership_contexts::build_roots(&prepared, []).expect("ordinary Build bodies");
        assert!(base.contexts.iter().any(|context| context.scope == selected && context.instance.is_none()));
        assert!(base.contexts.iter().any(|context| matches!(context.scope, SemanticExecutionAddress::ModuleInitialization(_))));
        assert!(base.contexts.iter().all(|context| context.instance.is_none()));
        let SemanticExecutionAddress::Callable(main) = selected else { panic!("ordinary selected function"); };
        let id = SemanticBodyId { module: main.function.module.clone(), name: "identity".into() };
        assert!(base.inventory.receipts().any(|receipt| receipt.query == SemanticQuery::CallableTemplates(id.clone())));
        assert!(base.inventory.receipts().any(|receipt| receipt.query == SemanticQuery::BuildInventory));
        let super::super::SemanticLookup::Found(declarations) = prepared.semantic_templates(&id).result
            else { panic!("declared generic callable"); };
        let [template] = declarations.as_slice() else { panic!("one generic template"); };
        let instance = template.id.instance(vec![SemanticType::Primitive(SemanticPrimitive::U8)]).unwrap();
        let exported = Context::validated(&SemanticExecutionAddress::Callable(template.id.clone()), Some(&instance)).unwrap();
        let expanded = super::super::ownership_contexts::build_roots(&prepared, [exported.clone()]).unwrap();
        assert!(expanded.contexts.contains(&exported));
        assert_eq!(expanded.contexts.len(), base.contexts.len() + 1);
    }

    #[test]
    fn numeric_calls_share_an_instance_but_keep_distinct_call_site_reads() {
        use crate::scalar::{SemanticPrimitive, SemanticQuery};
        let (prepared, root) = prepare(r#"
generic T;
T(T) identity = fn(x) { x };
generic T;
T(T) relay = fn(x) { identity<T>(x) };
u8() inspect = fn { relay<u16>(11); relay<u8>(2); relay<u8>(3) };
"#);
        let caller = Context::validated(&root, None).unwrap();
        let selection = super::super::ownership_contexts::selected_contexts(&prepared, [caller.clone()]).unwrap();
        assert!(selection.selected.contains(&caller));
        let instances: BTreeSet<_> = selection.selected.iter().filter_map(|row| row.instance.as_ref())
            .map(|id| (id.template.function.name.as_str(), id.type_arguments.clone())).collect();
        let expected = ["relay", "identity"].into_iter().flat_map(|name|
            [SemanticPrimitive::U8, SemanticPrimitive::U16].map(|ty| (name, vec![SemanticType::Primitive(ty)])));
        assert_eq!(instances, expected.collect());
        let call_sites: BTreeSet<_> = selection.reads.receipts().filter_map(|row| match &row.query {
            SemanticQuery::Invocation { root: owner, ordinal } if owner == &root => Some(*ordinal),
            _ => None,
        }).collect();
        assert_eq!(call_sites.len(), 3);
    }

    #[test]
    fn size_queries_and_indexed_calls_keep_their_own_receipts_but_do_not_expand_bodies() {
        use crate::scalar::{SemanticFact, SemanticInvocationTarget as Call, SemanticLookup, SemanticQuery};
        let (project, root) = prepare(r#"
u64() constant = fn { 7 };
u64() inspect = fn {
    u64()[2] choices = [fn { 1 }, fn { 2 }];
    core.size_of<u8>();
    constant();
    choices[0]()
};
"#);
        let selection = super::super::ownership_contexts::selected_contexts(&project,
            [Context::validated(&root, None).unwrap()]).unwrap();
        let mut sites = Vec::new();
        for (query, fact) in selection.reads.reads() {
            if let (SemanticQuery::Invocation { root: caller, ordinal }, SemanticLookup::Found(SemanticFact::Invocation(call))) =
                (query, fact) {
                if caller == &root { sites.push((*ordinal, &call.target)); }
            }
        }
        assert_eq!(sites.len(), 3);
        assert!(sites.iter().any(|(_, target)| matches!(target, Call::Core(_))));
        assert!(sites.iter().any(|(_, target)| matches!(target, Call::Instance(_))));
        let opaque = sites.iter().filter_map(|(ordinal, target)| matches!(target, Call::Indirect).then_some(*ordinal))
            .collect::<BTreeSet<_>>();
        assert_eq!(opaque.len(), 1);
        assert_eq!(selection.opaque_calls.get(&root), Some(&opaque));
        let named = selection.selected.iter().filter_map(|context| match &context.scope {
            SemanticExecutionAddress::Callable(id) => Some(id.function.name.as_str()),
            _ => None,
        }).collect::<BTreeSet<_>>();
        assert_eq!(named, BTreeSet::from(["constant", "inspect"]));
    }

    #[test]
    fn a_binding_retains_the_selected_lane_and_records_the_rest_as_discards() {
        let (prepared, root) = prepare(r#"
(u8, u8)() pair = fn { 3, 4 };
u8() inspect = fn {
    u8 value = pair();
    value
};
"#);
        let mut query = prepared.semantic_queries();
        let local = lower_local_origins(&mut query, &root).expect("closed binding initializer");
        let [call] = local.calls.as_slice() else { panic!("one call"); };
        let SemanticFlowPoint::Execute(SemanticNode::Expression(producer)) = call.invocation.execution
            else { panic!("expected exact call occurrence"); };
        let channels = local.transfers.iter().filter(|row| row.producer == producer).collect::<Vec<_>>();
        let [retained, discarded] = channels.as_slice() else { panic!("one result per channel"); };
        assert!(matches!(retained.target, TransferTarget::Binding(_)) && retained.projection == 0);
        assert!(matches!(discarded.target, TransferTarget::DiscardedOutput { .. }) && discarded.projection == 1);
        let observed = observe_body(&local, |_, _, _| IndexRelation::Unknown);
        assert!(!observed.unresolved_transfers.iter().any(|&index| local.transfers[index].producer == producer));
    }

    #[test]
    fn a_single_argument_consumes_only_one_nested_call_lane() {
        let (prepared, root) = prepare(r#"
(u8, u8)() pair = fn { 3, 4 };
u8(u8) identity = fn(value) { value };
u8() inspect = fn { identity(pair()) };
"#);
        let mut query = prepared.semantic_queries();
        let local = lower_local_origins(&mut query, &root).expect("closed argument evaluations");
        let pair = local.calls.iter().find(|row| row.invocation.call.signature.outputs.len() == 2)
            .expect("selected multi-output producer");
        let SemanticFlowPoint::Execute(SemanticNode::Expression(producer)) = pair.invocation.execution
            else { panic!("expected exact call occurrence"); };
        let channels = local.transfers.iter().filter(|row| row.producer == producer).collect::<Vec<_>>();
        let [retained, discarded] = channels.as_slice() else { panic!("one result per channel"); };
        assert!(matches!(retained.target, TransferTarget::Argument { position: 0, .. }) && retained.projection == 0);
        assert!(matches!(discarded.target, TransferTarget::DiscardedOutput { .. }) && discarded.projection == 1);
        assert_eq!(local.point_anchors[discarded.commit.0], SemanticFlowPoint::Leave(SemanticNode::Expression(producer)));
    }

    #[test]
    fn runtime_read_of_an_unconditional_edge_is_only_for_an_exact_call_continuation() {
        use super::super::ownership_analysis::{derive, BodyDerivation, EdgeEvidence, RuntimeEvidence};
        let (prepared, root) = prepare("u8() value = fn { 7 }; u8() inspect = fn { value() };");
        let context = Context::validated(&root, None).unwrap();
        let analysis = derive(&prepared, [context.clone()], |_, _| IndexRelation::Unknown);
        let Some(BodyDerivation::Observed { local, .. }) = analysis.bodies.get(&context) else {
            panic!("well-typed callable body");
        };
        let [call] = local.calls.as_slice() else { panic!("one exact invocation"); };
        let SemanticFlowPoint::Execute(node) = call.invocation.execution else { panic!("call execute point"); };
        let hints = &analysis.runtime_evidence[&context];
        let next = hints.iter().filter_map(|row| match &row.result {
            RuntimeEvidence::Edge { query, relation } if query.guard == crate::scalar::SemanticFlowGuard::Next =>
                Some((query, relation)),
            _ => None,
        }).collect::<Vec<_>>();
        let [(edge, relation)] = next.as_slice() else { panic!("only normal call continuation is queried"); };
        assert_eq!(edge.from, call.invocation.execution);
        assert_eq!(edge.to, SemanticFlowPoint::Leave(node));
        assert_eq!(**relation, EdgeEvidence::Unresolved);
        assert!(!local.graph.impossible.iter().any(|&index| {
            let row = &local.graph.edges[index];
            local.point_anchors[row.from.0] == edge.from && local.point_anchors[row.to.0] == edge.to
        }));
    }

    #[test]
    fn descriptor_pass_only_proves_a_local_environment_for_an_unused_formal() {
        use super::super::ownership_analysis::{derive_from_roots, BodyDerivation};
        use super::super::ownership_closures::CellPlacement;
        for (parameter, body, expected) in [("_", "7", CellPlacement::Local), ("input", "input()", CellPlacement::NeedsEscapeProof)] {
            let declarations = format!(r#"
u8((u8())) receive = fn({parameter}) {{ {body} }};
u8() inspect = fn {{
    u8 value = 5;
    u8() descriptor = fn {{ value }};
    receive(descriptor)
}};
"#);
            let (prepared, root) = prepare(&declarations);
            let caller = Context::validated(&root, None).unwrap();
            let result = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown,
                |_, _| None).expect("closed typed descriptors");
            let Some(BodyDerivation::Observed { environments, .. }) = result.analysis.bodies.get(&caller)
                else { panic!("expected caller body"); };
            let [environment] = environments.as_slice() else { panic!("one captured local cell"); };
            let plan = result.analysis.refined_environment_placement(&caller, &environment.cell).unwrap();
            assert_eq!(plan.placement, expected);
            assert_eq!(plan.confined_passes.len(), usize::from(expected == CellPlacement::Local));
        }
    }

    #[test]
    fn a_statement_discards_the_frozen_previous_move_only_value_before_leaving_its_scope() {
        let (prepared, root) = prepare(r#"
u8() inspect = fn {
    u8 first = 1;
    u8 second = 2;
    *!u8 writable = &!first;
    writable = &!second;
    7
};
"#);
        let mut query = prepared.semantic_queries();
        let local = lower_local_origins(&mut query, &root).expect("closed assignment transfer");
        let [old] = local.old_value_discards.as_slice() else { panic!("one authored previous-value discard"); };
        assert!(matches!(old.source.storage_root(), Some(SemanticStorageFact::Local(_))));
        assert!(matches!(local.point_anchors[old.previous.0], SemanticFlowPoint::PreviousValues(_)));
        assert!(matches!(local.point_anchors[old.overwritten.0], SemanticFlowPoint::Install { .. }));
        assert_eq!(old.discarded, old.overwritten);
    }

    fn borrow_probe(declarations: &str) -> (LocalOriginFacts, Point, Origin) {
        let (prepared, root) = prepare(declarations);
        let mut query = prepared.semantic_queries();
        let facts = lower_local_origins(&mut query, &root).expect("local reference facts");
        let access = ownership_prepare::place_accesses(&mut query, &root).expect("prepared accesses");
        let dereference = access.places.iter().find(|effect| effect.intent == AccessIntent::Observe)
            .expect("expected a valid load");
        let PlaceRoot::CheckedReference { value: SemanticNode::Expression(occurrence), .. } = dereference.place.root
        else { panic!("expected a checked referent"); };
        let origin = facts.keys[&OriginKey::Value { occurrence, output: 0 }];
        let point = facts.points[&dereference.point];
        (facts, point, origin)
    }

    #[test]
    fn returned_callable_captures_the_lexical_binding_cell() {
        let (prepared, root) = prepare(r#"
i32(i32)(i32) inspect = fn(amount) {
    i32(i32) add = fn(value) {
        value + amount
    };
    add
};
"#);
        let mut query = prepared.semantic_queries();
        let facts = lower_local_origins(&mut query, &root).expect("same prepared capture topology");
        let [closure] = facts.closures.as_slice() else { panic!("expected one construction"); };
        let [cell] = closure.construction.cells.as_slice() else { panic!("expected one outer cell"); };
        assert_eq!(cell.owner, root);
        assert!(matches!(cell.storage, SemanticStorageFact::Local(_)));
        assert_ne!(closure.at, facts.completion);
        assert!(matches!(closure.construction.invocation_root, SemanticExecutionAddress::Closure { .. }));
        let observations = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        assert!(observations.descriptors.iter().any(|row|
            matches!(row.demand, super::super::ownership_closures::DescriptorDemand::Publication { .. })
                && row.constructions == [0]
                && !row.includes_unresolved));
        let [environment] = observations.environment_cells.as_slice() else { panic!("expected one shared cell"); };
        assert_eq!(&environment.cell, cell);
        assert_eq!(environment.descriptors, [0]);
        assert_eq!(environment.publications.len(), 1);
        assert_eq!(environment.placement, super::super::ownership_closures::CellPlacement::Promote);
    }

    #[test]
    fn misaddressed_runtime_answers_do_not_change_a_prepared_branch() {
        use super::super::ownership_analysis::{derive_from_roots_with_runtime_facts, EdgeEvidence,
            RuntimeEdgeObservation, RuntimeFacts};
        use super::super::ownership_summaries::SummarySource;
        struct Reversed;
        impl RuntimeFacts for Reversed {
            fn compare_indexes(&mut self, _: &Context, _: IndexComparison<SemanticFlowPoint>) -> IndexRelation {
                IndexRelation::Unknown
            }
            fn observe_edges(&mut self, _: &Context, edges: &[super::super::SemanticFlowEdge])
                -> Vec<RuntimeEdgeObservation>
            {
                edges.iter().rev().map(|&query| RuntimeEdgeObservation {
                    query, relation: EdgeEvidence::Impossible, reads: None,
                }).collect()
            }
        }
        let (prepared, root) = prepare(r#"
*u8(bool, *u8, *u8) inspect = fn(pick, first, second) {
    if (pick) { first } else { second }
};
"#);
        let caller = Context::validated(&root, None).expect("prepared root");
        let derivation = derive_from_roots_with_runtime_facts(&prepared, [caller.clone()], Reversed)
            .expect("source branches");
        assert_eq!(derivation.analysis.returns[&(caller.clone(), 0)],
            BTreeSet::from([SummarySource::Formal(1), SummarySource::Formal(2)]));
        assert!(derivation.analysis.runtime_evidence.get(&caller).is_none_or(Vec::is_empty));
    }

    #[test]
    fn runtime_evidence_can_remove_only_the_proven_impossible_predecessor() {
        use super::super::ownership_analysis::{EdgeEvidence, RuntimeFacts};
        struct KnownAlways;
        impl RuntimeFacts for KnownAlways {
            fn compare_indexes(&mut self, _: &Context, _: IndexComparison<SemanticFlowPoint>) -> IndexRelation {
                IndexRelation::Unknown
            }
            fn edge(&mut self, _: &Context, edge: super::super::SemanticFlowEdge) -> EdgeEvidence {
                // The benign callee always returns true. Exercise the
                // interface with that explicit evidence, not a Check PASS.
                if matches!(edge.guard, SemanticFlowGuard::Boolean { value: false, .. }) {
                    EdgeEvidence::Impossible
                } else { EdgeEvidence::Unresolved }
            }
        }
        let (prepared, root) = prepare(r#"
bool() always = fn { true };
*u8(*u8, *u8) inspect = fn(first, second) {
    if (always()) { first } else { second }
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let result = super::super::ownership_analysis::derive_from_roots_with_runtime_facts(
            &prepared, [caller.clone()], KnownAlways,
        ).expect("exact typed roots");
        use super::super::ownership_analysis::RuntimeEvidence;
        assert!(result.analysis.runtime_evidence[&caller].iter().any(|row| matches!(row.result,
            RuntimeEvidence::Edge { relation: EdgeEvidence::Impossible, .. })));
        assert!(result.analysis.runtime_evidence[&caller].iter().any(|row| matches!(row.result,
            RuntimeEvidence::Edge { relation: EdgeEvidence::Unresolved, .. })));
        use super::super::ownership_summaries::SummarySource;
        assert_eq!(result.analysis.returns[&(caller, 0)], BTreeSet::from([SummarySource::Formal(0)]));
    }

    #[test]
    fn structural_ownership_roots_expand_exact_instantiated_callees() {
        let (prepared, root) = prepare(r#"
generic T;
T(T) inner = fn(value) { value };
generic U;
U(U) outer = fn(value) { inner<U>(value) };
*u8(*u8) inspect = fn(value) { outer<*u8>(value) };
"#);
        let context = Context::validated(&root, None).unwrap();
        let result = super::super::ownership_analysis::derive_from_roots(&prepared, [context.clone()],
            |_, _| IndexRelation::Unknown, |_, _| None).expect("finite exact specialization closure");
        assert!(result.opaque_calls.is_empty());
        let names = result.analysis.bodies.keys().filter_map(|context| match &context.scope {
            SemanticExecutionAddress::Callable(id) => Some(id.function.name.as_str()),
            _ => None,
        }).collect::<BTreeSet<_>>();
        assert_eq!(names, BTreeSet::from(["inner", "inspect", "outer"]));
        assert!(result.analysis.bodies.keys().filter(|body| **body != context).all(|body|
            body.instance.as_ref().is_some_and(|instance|
                matches!(instance.type_arguments.as_slice(), [SemanticType::CheckedReference { .. }]))));
        assert!(result.selection_reads.reads().any(|(query, _)|
            matches!(query, SemanticQuery::Invocation { root: observed, .. } if *observed == root)));
    }

    #[test]
    fn published_descriptor_keeps_the_formal_reference_received_at_entry() {
        let (prepared, root) = prepare(r#"
*u8()(*u8) inspect = fn(input) {
    *u8() capture = fn { input };
    capture
};
"#);
        let mut query = prepared.semantic_queries();
        let facts = lower_local_origins(&mut query, &root).expect("prepared capture");
        let observed = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        let [incoming] = facts.incoming_loans.as_slice() else { panic!("one entry reference"); };
        let [captured] = observed.captured_publications.as_slice() else { panic!("one published capture"); };
        assert_eq!(captured.possible_loans, [incoming.loan]);
        assert_eq!(captured.point, facts.completion);
    }

    #[test]
    fn returned_callable_refers_to_the_actual_call_not_a_caller_local_construction() {
        let (prepared, root) = prepare(r#"
u8()(u8) make = fn(value) {
    u8() capture = fn { value };
    capture
};
u8() inspect = fn {
    u8() retained = make(4);
    retained()
};
"#);
        let mut query = prepared.semantic_queries();
        let facts = lower_local_origins(&mut query, &root).expect("prepared callable output");
        let observed = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        let selection = observed.descriptors.iter().find(|row| matches!(row.demand,
            super::super::ownership_closures::DescriptorDemand::Invocation { .. }
        )).expect("prepared retained invocation");
        let [port] = selection.invocation_outputs.as_slice() else {
            panic!("one callable-producing invocation");
        };
        assert!(selection.constructions.is_empty());
        assert_eq!(port.output, 0);
        let super::super::SemanticInvocationTarget::Instance(id) = &facts.calls[port.invocation].invocation.call.target
            else { panic!("typed make body"); };
        assert_eq!(id.template.function.name, "make");
        let callee = Context::validated(&SemanticExecutionAddress::Callable(id.template.clone()), None).unwrap();
        let caller = facts.context.clone();
        let result = super::super::ownership_analysis::derive(&prepared, [caller.clone(), callee.clone()],
            |_, _| IndexRelation::Unknown);
        use super::super::ownership_descriptor_summary::{DescriptorPort, Provider};
        let super::super::ownership_closures::DescriptorDemand::Invocation { index } = selection.demand
            else { panic!("invocation"); };
        let providers = &result.reached_descriptors[&DescriptorPort::Invocation { caller, index }];
        assert_eq!(providers, &BTreeSet::from([Provider::Lexical { body: callee, construction: 0 }]));
    }

    #[test]
    fn returned_callable_formal_is_substituted_at_each_prepared_call() {
        let (prepared, root) = prepare(r#"
u8()((u8())) bounce = fn(input) { input };
u8() inspect = fn {
    u8 first = 4;
    u8 second = 5;
    u8() left = fn { first };
    u8() right = fn { second };
    u8() returned = bounce(left);
    bounce(right);
    returned()
};
"#);
        let mut session = prepared.semantic_queries();
        let local = lower_local_origins(&mut session, &root).expect("local callable origin");
        let super::super::SemanticInvocationTarget::Instance(id) = &local.calls[0].invocation.call.target
            else { panic!("direct higher-order call"); };
        let callee = Context::validated(&SemanticExecutionAddress::Callable(id.template.clone()), None).unwrap();
        let caller = local.context.clone();
        let result = super::super::ownership_analysis::derive(&prepared, [caller.clone(), callee],
            |_, _| IndexRelation::Unknown);
        use super::super::ownership_descriptor_summary::{DescriptorPort, Provider};
        let reaches = &result.reached_descriptors[&DescriptorPort::Invocation { caller: caller.clone(), index: 2 }];
        assert_eq!(reaches, &BTreeSet::from([Provider::Lexical { body: caller, construction: 0 }]));
    }

    #[test]
    fn selected_field_uses_its_own_callable_not_its_sibling() {
        let (prepared, root) = prepare(r#"
struct Handler {
    u8(u8) invoke;
    u8(u8) unused;
}
u8() inspect = fn {
    u8 amount = 4;
    u8(u8) add = fn(value) { value + amount };
    u8(u8) identity = fn(value) { value };
    Handler handler = {.invoke = add, .unused = identity};
    handler.invoke(7)
};
"#);
        let mut query = prepared.semantic_queries();
        let facts = lower_local_origins(&mut query, &root).expect("prepared callable field");
        let observed = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        let selected = observed.descriptors.iter().find(|row| matches!(row.demand,
            super::super::ownership_closures::DescriptorDemand::Invocation { .. }
        )).expect("field selected at invocation");
        let [provider] = selected.constructions.as_slice() else { panic!("one field provider"); };
        assert!(!selected.includes_unresolved);
        assert_eq!(facts.closures[*provider].construction.cells.len(), 1);
    }

    #[test]
    fn conditional_descriptor_uses_only_the_reaching_body_providers() {
        let (prepared, root) = prepare(r#"
u8(bool) inspect = fn(choose) {
    u8 first = 4;
    u8 second = 5;
    u8() left = fn { first };
    u8() right = fn { second };
    u8() unrelated = fn { 7 };
    unrelated;
    u8() selected = if (choose) { left } else { right };
    selected()
};
"#);
        let mut query = prepared.semantic_queries();
        let facts = lower_local_origins(&mut query, &root).expect("prepared callable join");
        let observations = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        let selection = observations.descriptors.iter().find(|row|
            matches!(row.demand, super::super::ownership_closures::DescriptorDemand::Invocation { .. })
        ).expect("selected descriptor");
        assert_eq!(selection.constructions.len(), 2);
        assert!(!selection.includes_unresolved);
        assert!(selection.constructions.iter().all(|&id| !facts.closures[id].construction.cells.is_empty()));
    }

    #[test]
    fn a_selected_closure_observes_the_current_captured_reference_cell() {
        let (prepared, root) = prepare(r#"
u8() inspect = fn {
    u8 first = 4;
    u8 second = 5;
    *u8 alias = &first;
    *u8() read = fn { alias };
    alias = &second;
    *u8 current = read();
    *current
};
"#);
        let mut query = prepared.semantic_queries();
        let facts = lower_local_origins(&mut query, &root).expect("prepared capture transport");
        let [_, updated] = facts.sites.as_slice() else { panic!("expected both initial and updated references"); };
        let observed = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        let [captured] = observed.captured_call_values.as_slice() else { panic!("expected one captured reference cell"); };
        assert_eq!(captured.possible_loans, vec![updated.loan]);
        assert!(captured.origin.is_some());
        assert_eq!(captured.point, facts.calls[captured.invocation].point);
    }

    #[test]
    fn lexical_callee_owns_the_actual_typed_value_parameter() {
        use super::super::ownership_analysis::{derive_from_roots, BodyDerivation, ResourcePort};
        use super::super::ownership_resources::Placement;
        let (prepared, root) = prepare(r#"
struct Packet { u8 value; }
u8() inspect = fn {
    u8(Packet) consume = fn(packet) { packet.value };
    Packet packet = {.value = 4};
    consume(packet)
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let result = derive_from_roots(&prepared, [caller.clone()], |_, _| IndexRelation::Unknown, |_, _| None)
            .expect("prepared lexical call");
        let BodyDerivation::Observed { local, .. } = &result.analysis.bodies[&caller]
            else { panic!("prepared caller"); };
        let (receiver, packet) = local.bindings.iter().enumerate()
            .find(|(_, binding)| binding.ty == local.calls[0].invocation.call.signature.inputs[0])
            .expect("one actual packet");
        let [materialization] = local.topology().outgoing(packet.install) else { panic!("one placement"); };
        let planned = result.analysis.standard_call_handoff(
            &caller, local.calls[0].invocation.selection, 0, Placement { receiver, materialization: *materialization }, None,
        ).expect("the unique lexical body receives the actual allocation");
        assert!(matches!(planned.boundary.callee.scope, SemanticExecutionAddress::Closure { .. }));
        assert_eq!(planned.boundary.formal, ResourcePort::Formal { position: 0 });
        assert!(planned.caller_releases.is_empty());
        assert_eq!(planned.transferred.len(), 1);
        assert_eq!(planned.callee.local_releases.len(), 1);
    }

    #[test]
    fn owned_actual_selects_the_callees_value_formal() {
        let (prepared, root) = prepare(r#"
struct Packet {
    u8 value;
}
u8(Packet) consume = fn(packet) { packet.value };
u8() inspect = fn {
    Packet packet = {.value = 4};
    consume(packet)
};
"#);
        let caller = Context::validated(&root, None).unwrap();
        let result = super::super::ownership_analysis::derive_from_roots(&prepared, [caller.clone()],
            |_, _| IndexRelation::Unknown, |_, _| None).expect("prepared direct call");
        let super::super::ownership_analysis::BodyDerivation::Observed { local, .. } = &result.analysis.bodies[&caller]
            else { panic!("prepared caller"); };
        let moved = result.analysis.direct_owner_call(&caller, local.calls[0].invocation.selection, 0)
            .expect("one actual owned movement");
        assert_eq!(moved.formal, super::super::ownership_analysis::ResourcePort::Formal { position: 0 });
        assert_eq!(moved.possible_handoffs.len(), 1);
        assert_eq!(moved.executed, local.calls[0].invocation.execution);
        // The planner takes a placement decision as an input. This
        // exercises the handoff if that backing has already materialized.
        let [binding] = local.bindings.as_slice() else { panic!("one caller binding"); };
        let materialization = local.graph.edges.iter().position(|edge| edge.from == binding.install)
            .expect("typed placement edge");
        let planned = result.analysis.standard_call_handoff(&caller, local.calls[0].invocation.selection, 0,
            super::super::ownership_resources::Placement { receiver: 0, materialization }, None)
            .expect("paired owner planning");
        assert_eq!(planned.boundary, moved);
        assert!(planned.caller_releases.is_empty());
        assert_eq!(planned.transferred.len(), 1);
        assert_eq!(planned.callee.local_releases.len(), 1);
        assert!(planned.callee.returned_owner.is_empty());
        use super::super::ownership_emission::{LocalPlacement, LocalStoragePlan, OwnedArgumentPlacement};
        let edge = &local.graph.edges[materialization];
        let request = OwnedArgumentPlacement {
            selected: local.calls[0].invocation.selection, formal: 0, returned_owner: None,
            caller_allocation: LocalStoragePlan { receiver: local.resource_ports().bindings[0].clone(),
                placement: LocalPlacement::Owned(super::super::SemanticFlowEdge {
                    from: local.point_anchors[edge.from.0], to: local.point_anchors[edge.to.0],
                    guard: local.edge_guards[materialization],
                }),
            },
        };
        let emitter = result.analysis.standard_argument_emission_plan(&caller, &request)
            .expect("bound producer and receiving formal");
        let effects = emitter.bind(&prepared, &caller).expect("same Prepare and caller");
        assert_eq!(effects.transferred, planned.transferred);
        assert_eq!(effects.callee.local_releases, planned.callee.local_releases);
        assert!(emitter.bind(&prepared, &effects.boundary.callee).is_none());
    }

    #[test]
    fn owning_formal_uses_the_callee_scope_without_another_birth() {
        use super::super::ownership_analysis::{formal_owner_schedule, ResourcePort};
        let (prepared, root) = prepare(r#"
struct Packet {
    u8 value;
}
u8(Packet) inspect = fn(packet) { packet.value };
"#);
        let mut query = prepared.semantic_queries();
        let facts = lower_local_origins(&mut query, &root).expect("prepared body");
        let observed = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        let plan = formal_owner_schedule(&facts, &observed, 0, None)
            .expect("proof input says the caller already handed off the standard backing");
        let [release] = plan.local_releases.as_slice() else { panic!("one owning formal endpoint"); };
        assert_eq!(release.allocation, ResourcePort::Formal { position: 0 });
        assert_eq!(release.holder, release.allocation);
        assert!(plan.returned_owner.is_empty());
    }

    #[test]
    fn consuming_a_noncopy_struct_points_to_its_actual_source() {
        let (prepared, root) = prepare(r#"
struct Packet {
    u8 value;
}
u8() inspect = fn {
    Packet first = {.value = 4};
    Packet second = first;
    second.value
};
"#);
        let mut query = prepared.semantic_queries();
        let facts = lower_local_origins(&mut query, &root).expect("same prepared transfer channels");
        let (moves, _) = move_candidates(&facts);
        let [moved] = moves.as_slice() else { panic!("expected one existing-source move"); };
        let PlaceRoot::Storage(from) = &moved.place.root else { panic!("expected direct source"); };
        assert!(moved.place.steps.is_empty());
        let index = *moved.destinations.first().expect("destination binding");
        let TransferTarget::Binding(to) = &facts.transfers[index].target else { panic!("expected binding"); };
        assert_ne!(from, to);
        assert_ne!(moved.at, facts.transfers[index].commit);
        let observed = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        assert_eq!(observed.moved_storage, moves);
        assert!(observed.moved_uses.is_empty());
    }

    #[test]
    fn a_reference_in_a_record_flows_through_its_selected_field_only() {
        let (facts, point, origin) = borrow_probe(r#"
struct Pair {
    *u8 left;
    *u8 right;
}
u8() inspect = fn {
    u8 first = 4;
    u8 second = 5;
    Pair pair = {.left = &first, .right = &second};
    *u8 selected = pair.left;
    *selected
};
"#);
        let [left, right] = facts.sites.as_slice() else { panic!("expected two independent loans"); };
        let mut solver = Origins::new(&facts.graph);
        assert_eq!(solver.resolve_live(Candidate { point, origin, loan: left.loan }), OriginVerdict::ReachesPoint);
        assert_ne!(solver.resolve_live(Candidate { point, origin, loan: right.loan }), OriginVerdict::ReachesPoint);
    }

    #[test]
    fn aggregate_output_demands_only_the_consumed_reference_field() {
        let (facts, _, _) = borrow_probe(r#"
struct Pair {
    *u8 left;
    *u8 right;
}
Pair(Pair) carry = fn(input) { input };
u8() inspect = fn {
    u8 a = 4;
    u8 b = 5;
    Pair before = {.left = &a, .right = &b};
    Pair after = carry(before);
    *u8 selected = after.left;
    *selected
};
"#);
        let [port] = facts.projected_call_outputs.as_slice() else {
            panic!("expected one demand from the selected call");
        };
        assert!(matches!(port.suffix.as_slice(),
            [super::super::ownership_subplaces::Segment::Field { name, .. }] if name == "left"));
        assert_eq!(port.output, 0);
        assert!(matches!(&facts.calls[port.invocation].invocation.call.target,
            super::super::SemanticInvocationTarget::Instance(id) if id.template.function.name == "carry"));
    }

    #[test]
    fn aggregate_parameter_demand_identifies_its_selected_field() {
        let (facts, _, _) = borrow_probe(r#"
struct Pair {
    *u8 left;
    *u8 right;
}
u8(Pair) inspect = fn(input) {
    *u8 selected = input.right;
    *selected
};
"#);
        let [port] = facts.projected_formal_inputs.as_slice() else {
            panic!("expected one formal leaf demand");
        };
        assert_eq!(port.position, 0);
        assert!(matches!(port.suffix.as_slice(),
            [super::super::ownership_subplaces::Segment::Field { name, .. }] if name == "right"));
    }

    #[test]
    fn projected_result_read_preserves_its_declared_reference_mode() {
        // Both fields have the same pointee type. It is the selected field
        // of this invocation result, not its sibling, which sets the mode.
        for (selected, shared, write) in [
            ("reader", true, ""), ("writer", false, ""),
            ("reader", true, "\n    x = 6;"), ("writer", false, "\n    x = 6;"),
        ] {
            let source = format!(r#"
struct Pair {{
    *u8 reader;
    *!u8 writer;
}}
Pair(Pair) carry = fn(input) {{ input }};
u8() inspect = fn {{
    u8 x = 4;
    u8 y = 5;
    Pair before = {{.reader = &x, .writer = &!y}};
    Pair after = carry(before);{write}
    *after.{selected}
}};
"#);
            let (prepared, root) = prepare(&source);
            let facts = lower_local_origins(&mut prepared.semantic_queries(), &root).expect("prepared field read");
            let reads = facts.places.iter().enumerate().filter(|(_, access)|
                access.intent == AccessIntent::Observe && matches!(access.place.root, PlaceRoot::CheckedReference { .. }))
                .map(|(index, _)| index).collect::<Vec<_>>();
            let [read] = reads.as_slice() else { panic!("expected one checked referent load: {reads:?}"); };
            let [result] = facts.call_loans.as_slice() else { panic!("expected one demanded result leaf"); };
            assert!(matches!(result.projection.as_deref(),
                Some([super::super::ownership_subplaces::Segment::Field { name, .. }]) if name == selected));
            let observed = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
            // Even the shared port is not evidence that a write is safe:
            // the backing is not established by the field declaration.
            if !write.is_empty() {
                assert!(observed.access_candidates.iter().any(|candidate|
                    candidate.active == result.loan && facts.places[candidate.observation].intent == AccessIntent::Write));
            }
            let still_requires_refinement = observed.access_candidates.iter().any(|candidate|
                candidate.active == result.loan && candidate.observation == *read);
            assert_eq!(still_requires_refinement, !shared, "checking *after.{selected}");
            for candidate in observed.access_candidates.iter().filter(|candidate| candidate.active == result.loan) {
                assert!(candidate.checked.as_ref().is_none_or(|row| row.direct_authority.is_none()
                    && row.reborrow_authority.is_none()), "a result mode is not a grant");
            }
        }
    }

    #[test]
    fn unknown_array_index_keeps_its_obligation_but_not_a_fictitious_exclusive_mode() {
        for (ty, borrow, shared) in [("*u8", "&", true), ("*!u8", "&!", false)] {
            let (prepared, root) = prepare(&format!(r#"
u8(u64) inspect = fn(i) {{
    u8 x = 4;
    u8 y = 5;
    ({ty})[2] refs = [{borrow}x, {borrow}y];
    {ty} selected = refs[i];
    x = 6;
    *selected
}};
"#));
            let facts = lower_local_origins(&mut prepared.semantic_queries(), &root).expect("prepared array read");
            let [demand] = facts.dynamic_references.as_slice() else { panic!("expected one dynamic read"); };
            let [(occurrence, loan)] = facts.index_ports.as_slice() else { panic!("expected its unresolved port"); };
            assert_eq!(*occurrence, demand.occurrence);
            assert!(matches!(&demand.place.ty, SemanticType::CheckedReference { mutability, .. }
                if (*mutability == ScalarReferenceMutability::Shared) == shared));
            let observed = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
            assert_eq!(observed.reachable_dynamic_reads, [demand.at]);
            let candidates = observed.access_candidates.iter().filter(|row| row.active == *loan);
            assert!(candidates.clone().any(|row| facts.places[row.observation].intent == AccessIntent::Write));
            let checked_read = |row: &PotentialAccessConflict| {
                let place = &facts.places[row.observation];
                place.intent == AccessIntent::Observe && matches!(place.place.root, PlaceRoot::CheckedReference { .. })
            };
            assert_eq!(candidates.clone().any(checked_read), !shared, "{ty}");
            assert!(candidates.into_iter().all(|row| row.checked.as_ref().is_none_or(|checked|
                checked.direct_authority.is_none() && checked.reborrow_authority.is_none())));
        }
    }

    #[test]
    fn an_aggregate_join_transfers_only_the_selected_reference_fields() {
        let (facts, point, origin) = borrow_probe(r#"
struct Pair {
    *u8 left;
    *u8 right;
}
u8(bool) inspect = fn(choose) {
    u8 a = 4;
    u8 b = 5;
    u8 c = 6;
    u8 d = 7;
    Pair one = {.left = &a, .right = &b};
    Pair two = {.left = &c, .right = &d};
    Pair selected = if (choose) { one } else { two };
    *u8 saved = selected.left;
    *saved
};
"#);
        let [a, b, c, d] = facts.sites.as_slice() else { panic!("expected four loan origins"); };
        let mut solver = Origins::new(&facts.graph);
        for expected in [a, c] {
            assert_eq!(solver.resolve_live(Candidate { point, origin, loan: expected.loan }),
                OriginVerdict::ReachesPoint);
        }
        for excluded in [b, d] {
            assert_ne!(solver.resolve_live(Candidate { point, origin, loan: excluded.loan }),
                OriginVerdict::ReachesPoint);
        }
    }

    #[test]
    fn a_partial_move_does_not_consume_siblings_and_its_field_can_be_restored() {
        let (prepared, root) = prepare(r#"
struct Payload {
    u8 value;
}
struct Holder {
    Payload data;
    u8 other;
}
u8() inspect = fn {
    Holder holder = {.data = {.value = 4}, .other = 5};
    Payload saved = holder.data;
    u8 unaffected = holder.other;
    holder.data = {.value = 9};
    holder.data.value + unaffected + saved.value
};
"#);
        let mut query = prepared.semantic_queries();
        let facts = lower_local_origins(&mut query, &root).expect("prepared partial move transport");
        let observed = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        let [moved] = observed.moved_storage.as_slice() else { panic!("expected one existing-source move"); };
        assert_eq!(moved.place.steps.len(), 1);
        assert!(observed.moved_uses.is_empty());
    }

    #[test]
    fn an_acyclic_exclusive_reference_authorizes_its_own_normal_access() {
        let (prepared, root) = prepare(r#"
u8() inspect = fn {
    u8 data = 4;
    *!u8 writer = &!data;
    *writer = 5;
    *writer
};
"#);
        let mut query = prepared.semantic_queries();
        let facts = lower_local_origins(&mut query, &root).expect("prepared exclusive reference");
        let [site] = facts.sites.as_slice() else { panic!("expected one local loan"); };
        let observed = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        assert!(observed.access_candidates.iter().any(|row|
            row.checked.as_ref().is_some_and(|checked| checked.direct_authority == Some(site.loan))));
    }

    #[test]
    fn exclusive_formal_authorizes_its_own_use_without_claiming_its_backing() {
        let (prepared, root) = prepare(r#"
u8(*!u8) inspect = fn(writer) {
    *writer = 5;
    *writer
};
"#);
        let mut query = prepared.semantic_queries();
        let facts = lower_local_origins(&mut query, &root).expect("prepared exclusive formal");
        let [formal] = facts.incoming_loans.as_slice() else { panic!("expected one formal grant"); };
        assert!(facts.sites.is_empty());
        let observed = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        assert!(observed.access_candidates.iter().any(|row|
            row.checked.as_ref().is_some_and(|checked| checked.direct_authority == Some(formal.loan))));
    }

    #[test]
    fn an_instantiated_parameter_has_its_concrete_reference_ownership_policy() {
        let (prepared, root) = prepare(r#"
generic T;
T(T) inspect = fn(value) { value };
"#);
        let SemanticExecutionAddress::Callable(template) = &root else { panic!("expected template"); };
        let selected = template.instance(vec![SemanticType::CheckedReference {
            mutability: ScalarReferenceMutability::Shared,
            inner: Box::new(SemanticType::Primitive(super::super::SemanticPrimitive::U8)),
        }]).expect("concrete instance");
        let mut query = prepared.semantic_queries();
        let facts = lower_origins_in_context(&mut query, &root, Some(&selected)).expect("same typed template");
        assert_eq!(facts.context.instance.as_ref(), Some(&selected));
        let [input] = facts.incoming_loans.as_slice() else { panic!("expected the concrete reference port"); };
        let observed = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        assert_eq!(observed.call_ports.outputs, BTreeMap::from([(0, vec![input.loan])]));
    }

    #[test]
    fn a_retained_local_reference_follows_the_prepared_evaluation() {
        let (facts, point, origin) = borrow_probe(r#"
u8() inspect = fn {
    u8 data = 4;
    *u8 alias = &data;
    *alias
};
"#);
        let [site] = facts.sites.as_slice() else { panic!("expected one birth"); };
        assert_ne!(site.creation, point);
        assert!(matches!(site.place.root, PlaceRoot::Storage(_)));
        let mut pass = Origins::new(&facts.graph);
        assert_eq!(pass.resolve_live(Candidate { point, origin, loan: site.loan }), OriginVerdict::ReachesPoint);
    }

    #[test]
    fn checked_operand_keeps_the_prepared_local_loan_as_its_root() {
        let (facts, point, origin) = borrow_probe(r#"
u8() inspect = fn {
    u8 data = 4;
    *u8 alias = &data;
    *alias
};
"#);
        let mut pass = Origins::new(&facts.graph);
        let trace = checked_provenance(&facts, &mut pass, &binding_root_index(&facts), &mut HashMap::new(), point, origin);
        let loan = facts.sites[0].loan;
        assert_eq!(trace.operand, vec![loan]);
        assert_eq!(trace.roots, BTreeSet::from([loan]));
        let binding = &facts.bindings[trace.exact_binding_roots[&loan]];
        assert!(matches!(&facts.sites[0].place.root, PlaceRoot::Storage(storage) if storage == &binding.storage));
        assert!(trace.external.is_empty());
        assert!(!trace.incomplete);
    }

    #[test]
    fn unused_scalar_address_is_distinct_from_an_observed_address() {
        use super::super::ownership_resources::ScalarPlacement;
        let (prepared, root) = prepare(r#"
u8() inspect = fn {
    u8 unused =? 4;
    &unused;
    u8 observed = 5;
    *u8 alias = &observed;
    *alias
};
"#);
        let mut query = prepared.semantic_queries();
        let facts = lower_local_origins(&mut query, &root).expect("prepared scalar body");
        let observed = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        let [unused, live, _] = facts.bindings.as_slice() else { panic!("expected three bindings"); };
        assert!(unused.success_edge.is_some());
        assert!(live.success_edge.is_none());
        let placements = &observed.scalar_placements;
        assert_eq!(placements[0], ScalarPlacement::ValueOnly);
        assert_eq!(placements[1], ScalarPlacement::NeedsStorageProof);
    }

    #[test]
    fn scalar_only_access_can_elide_fixed_local_array_materialization() {
        use super::super::ownership_resources::ScalarPlacement;
        let (prepared, root) = prepare(r#"
u8() inspect = fn {
    u8[2] values = [4, 5];
    values[0]
};
"#);
        let mut query = prepared.semantic_queries();
        let facts = lower_local_origins(&mut query, &root).expect("prepared fixed local array");
        let observed = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        assert_eq!(observed.scalar_placements, [ScalarPlacement::ValueOnly]);
    }

    #[test]
    fn a_proven_inactive_closure_does_not_require_a_captured_scalar_slot() {
        use super::super::ownership_resources::ScalarPlacement;
        let (prepared, root) = prepare(r#"
u8(bool) inspect = fn(choose) {
    u8 number = 42;
    if (choose) {
        u8() read = fn { number };
        read()
    } else { 7 }
};
"#);
        let mut query = prepared.semantic_queries();
        let mut facts = lower_local_origins(&mut query, &root).expect("prepared closure body");
        let reachable = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        assert_eq!(reachable.scalar_placements[0], ScalarPlacement::NeedsStorageProof);
        let excluded = facts.edge_guards.iter().enumerate().filter_map(|(index, guard)|
            matches!(guard, SemanticFlowGuard::Boolean { value: true, .. }).then_some(index))
            .collect::<Vec<_>>();
        assert_eq!(excluded.len(), 1);
        std::sync::Arc::make_mut(&mut facts.graph.impossible).extend(excluded);
        let inactive = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        assert_eq!(inactive.scalar_placements[0], ScalarPlacement::ValueOnly);
    }

    #[test]
    fn fallible_materialization_keeps_distinct_success_and_failure_edges() {
        let (prepared, root) = prepare(r#"
u8(u8) emit = fn(value) { value };
i32() inspect = fn {
    u8[2] data =? [emit(2), emit(3)];
    if (&data == null) { 0 } else { 1 }
};
"#);
        let mut query = prepared.semantic_queries();
        let access = ownership_prepare::place_accesses(&mut query, &root).expect("prepared fallible binding");
        let [materialization] = access.fallible_materializations.as_slice() else {
            panic!("expected a single fallible binding");
        };
        let windows = access.binding_windows().expect("prepared lifetime windows");
        let [window] = windows.as_slice() else { panic!("expected a single local binding"); };
        assert_eq!(window.attempt, Some(materialization));
        assert_eq!(window.install, materialization.binding);
        assert_eq!(window.scope_exit, Some(SemanticFlowPoint::Leave(SemanticNode::Block(window.block))));

        use super::super::SemanticFlowGuard;
        assert_eq!(materialization.success.guard, SemanticFlowGuard::Materialized { success: true });
        assert_eq!(materialization.failure.guard, SemanticFlowGuard::Materialized { success: false });
        assert_ne!(materialization.success.to, materialization.failure.to);
        assert_eq!(materialization.success.from, materialization.failure.from);

        // Validate only the straightforward, nonescaping local obligation
        // corresponding to this prepared success edge. These facts do not
        // choose materialization for other bindings.
        use super::super::ownership_resources::{self as resources, Placement, State};
        let facts = lower_local_origins(&mut query, &root).expect("same prepared body");
        let [binding] = facts.bindings.as_slice() else { panic!("expected one binding"); };
        let ports = facts.resource_ports();
        assert!(matches!(ports.bindings.as_slice(),
            [super::super::ownership_analysis::ResourcePort::Binding { installed, receiver: 0, .. }]
                if *installed == materialization.binding));
        assert!(ports.fields.is_empty() && ports.explicit.is_empty());
        let success = binding.success_edge.expect("guarded success");
        let failure = binding.failure_edge.expect("guarded failure");
        assert_ne!(success, failure);
        assert_eq!(facts.graph.edges[success].from, facts.points[&materialization.success.from]);
        assert_eq!(facts.graph.edges[failure].to, facts.points[&materialization.failure.to]);
        let end = binding.lexical_exit.expect("local endpoint");
        assert_eq!(end, facts.completion);
        let observed = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        let route = resources::local_release_route(&facts, &observed,
            Placement { receiver: 0, materialization: success }).expect("local owner route");
        assert_eq!(route.holders, BTreeSet::from([0]));
        let result = route.obligations;
        assert!(result.edge_issues.is_empty() && result.exit_issues.is_empty());
        assert_eq!(result.at[&end], BTreeSet::from([State::Unmaterialized, State::Discharged]));
        assert!(!result.release.is_empty());
        let planned = super::super::ownership_analysis::local_release_schedule(&facts, &observed,
            Placement { receiver: 0, materialization: success }).expect("closed local release schedule");
        let [release] = planned.as_slice() else { panic!("one release at the authored owner exit"); };
        assert_eq!(release.edge.to, SemanticFlowPoint::Leave(SemanticNode::Block(window.block)));
        assert_eq!(release.allocation, release.holder);
    }

    #[test]
    fn checked_output_records_the_exact_invocation_pending_contract_substitution() {
        let (prepared, root) = prepare(r#"
*u8(*u8) carry = fn(value) { value };
*u8(*u8) inspect = fn(input) { carry(input) };
"#);
        let mut query = prepared.semantic_queries();
        let facts = lower_local_origins(&mut query, &root).expect("prepared call result");
        let [call] = facts.call_loans.as_slice() else { panic!("one result port expected"); };
        assert!(facts.sites.is_empty());
        assert_eq!(call.output, 0);
        let invocation = &facts.calls[call.invocation];
        assert_eq!(invocation.arguments.len(), 1);
        assert!(matches!(&invocation.invocation.call.target,
            super::super::SemanticInvocationTarget::Instance(id) if id.template.function.name == "carry"));
        assert_eq!(observe_body(&facts, |_, _, _| IndexRelation::Unknown).call_ports.outputs, BTreeMap::from([(0, vec![call.loan])]));
    }

    #[test]
    fn returned_reference_keeps_the_formal_origin_without_claiming_its_referent() {
        let (prepared, root) = prepare(r#"
*u8(*u8) inspect = fn(input) { input };
"#);
        let mut query = prepared.semantic_queries();
        let facts = lower_local_origins(&mut query, &root).expect("prepared return");
        let [incoming] = facts.incoming_loans.as_slice() else { panic!("one incoming port expected"); };
        assert!(facts.sites.is_empty());
        assert!(matches!(incoming.source, IncomingSource::Parameter { position: 0, .. }));
        assert_eq!(observe_body(&facts, |_, _, _| IndexRelation::Unknown).call_ports.outputs, BTreeMap::from([(0, vec![incoming.loan])]));
    }

    #[test]
    fn conditional_shared_reference_retains_an_origin_for_each_branch() {
        let (facts, point, origin) = borrow_probe(r#"
u8(bool) inspect = fn(choose) {
    u8 first = 4;
    u8 second = 5;
    *u8 selected = if (choose) { &first } else { &second };
    *selected
};
"#);
        let [first, second] = facts.sites.as_slice() else { panic!("expected two distinct births"); };
        let mut pass = Origins::new(&facts.graph);
        for site in [first, second] {
            assert_eq!(pass.resolve_live(Candidate { point, origin, loan: site.loan }), OriginVerdict::ReachesPoint);
        }
    }

    #[test]
    fn direct_write_with_live_reborrow_uses_the_replaced_parent_at_the_join() {
        use super::super::ownership_analysis::{derive, BodyDerivation, StructuralOwnershipProblem};
        let (prepared, root) = prepare(r#"
u8(bool) inspect = fn(choose) {
    u8 old = 4;
    u8 intermediate = 5;
    u8 current = 6;
    *!u8 parent = &!old;
    if (choose) { parent = &!intermediate; };
    parent = &!current;
    *u8 reader = &(*parent);
    old = 7;
    current = 8;
    *reader
};
"#);
        let context = Context::validated(&root, None).unwrap();
        let analysis = derive(&prepared, [context.clone()], |_, _| IndexRelation::Unknown);
        let BodyDerivation::Observed { local, observed, .. } = &analysis.bodies[&context]
            else { panic!("missing prepared inspect body"); };
        let [old, _, current, reader] = local.sites.as_slice() else { panic!("expected four loan sites"); };
        assert_eq!(observed.reborrow_grants.get(&reader.loan), Some(&vec![current.loan]));
        let direct_write = |site: &PreparedPlace| {
            let points = local.places.iter()
                .filter(|row| row.intent == AccessIntent::Write && row.place == *site)
                .map(|row| row.point).collect::<Vec<_>>();
            let [point] = points.as_slice() else { panic!("expected one direct write, got {points:?}"); };
            *point
        };
        let old_write = direct_write(&old.place);
        let current_write = direct_write(&current.place);
        let findings = analysis.structural_findings()
            .filter(|(actual, _)| *actual == &context)
            .map(|(_, finding)| (finding.issue, finding.kind)).collect::<Vec<_>>();
        assert!(findings.contains(&(current_write, StructuralOwnershipProblem::OverlappingLiveLoan)),
            "the write to the current referent must report a live overlap, not just uncertainty: {findings:?}");
        assert!(findings.iter().all(|(point, _)| *point != old_write),
            "the replaced, disjoint storage must not retain a conflict: {findings:?}");
    }

    #[test]
    fn independently_borrowed_direct_scalars_avoid_precise_conflict_analysis() {
        let (facts, _, _) = borrow_probe(r#"
u8() inspect = fn {
    u8 first = 4;
    u8 second = 5;
    *!u8 left = &!first;
    *!u8 right = &!second;
    *left + *right
};
"#);
        let full = observe_body_from_origins(&facts, super::super::ownership_closures::observe_descriptors(&facts),
            |_| IndexRelation::Unknown, Origins::new(&facts.graph), Default::default());
        let BodyObservations { borrow_candidates: candidates, access_candidates, stats, direct_read_work, scalar_placements, .. } =
            observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        assert_eq!(scalar_placements, full.scalar_placements);
        assert_eq!(scalar_placements, [super::super::ownership_resources::ScalarPlacement::NeedsStorageProof; 4]);
        assert_eq!(access_candidates, full.access_candidates);
        assert_eq!(candidates, full.borrow_candidates);
        eprintln!("direct reads: baseline {:?}, receipt {:?}, construction {:?}", full.stats, stats, direct_read_work);
        let new_states = stats.point_origins_examined + stats.joint_point_origins_examined
            + direct_read_work.preparation_rows + direct_read_work.visited_points + direct_read_work.assignment_rows
            + direct_read_work.issuance_rows + direct_read_work.checked_reads + direct_read_work.placement_lookups;
        assert!(new_states < full.stats.point_origins_examined + full.stats.joint_point_origins_examined,
            "no aggregate state-visit improvement");
        assert!(candidates.is_empty());
        assert_eq!(stats.candidates_refined, 0);
    }

    #[test]
    fn direct_read_receipts_preserve_candidates_outside_single_owned_origin() {
        const OBSERVED_AND_DISCARDED_ADDRESS: &str =
            "u8() inspect = fn { u8 x = 4; &x; u8 y = 5; *u8 alias = &y; *alias };";
        for (source, read_count) in [
            (OBSERVED_AND_DISCARDED_ADDRESS, 1),
            ("u8() inspect = fn { u8 x = 2; *!u8 a = &!x; *!u8 b = &!x; *a + *b };", 2),
            ("u8() inspect = fn { u8 x = 2; *u8 a = &x; *u8 b = &x; *a + *b };", 2),
            ("u8() inspect = fn { u8 x = 2; *!u8 a = &!x; *u8 b = &(*a); *b };", 0),
            ("u8(bool) inspect = fn(c) { u8 x = 2; u8 y = 3; *u8 r = &x; if (c) { r = &y; }; *r };", 0),
            ("u8() inspect = fn { u8 x = 2; u8 y = 3; *u8 r = &x; r = &y; *r };", 0),
            ("u8(bool) inspect = fn(c) { u8 x = 2; *u8 r = &x; if (c) { r = null; }; if (r == null) { 0 } else { *r } };", 0),
            ("u8(*!u8) inspect = fn(input) { *input };", 0),
            ("u8(u64) inspect = fn(i) { u8[2] x = [2, 3]; *u8 a = &x[i]; *a };", 0),
        ] {
            let (prepared, root) = prepare(source);
            let facts = lower_local_origins(&mut prepared.semantic_queries(), &root).unwrap();
            let (solver, receipts) = super::super::ownership_direct_receipt::DirectReads::observe(&facts);
            let count = facts.places.iter().filter(|row| matches!(row.intent, AccessIntent::Observe))
                .filter_map(|row| {
                    let PlaceRoot::CheckedReference { value: SemanticNode::Expression(id), .. } = row.place.root else { return None; };
                    let origin = *facts.keys.get(&OriginKey::Value { occurrence: id, output: 0 })?;
                    receipts.at(facts.points[&row.point], origin)
                }).count();
            assert_eq!(count, read_count, "{source}");
            let descriptors = || super::super::ownership_closures::observe_descriptors(&facts);
            let full = observe_body_from_origins(&facts, descriptors(), |_| IndexRelation::Unknown,
                Origins::new(&facts.graph), Default::default());
            let fast = observe_body_from_origins(&facts, descriptors(), |_| IndexRelation::Unknown, solver, receipts);
            assert_eq!(fast.borrow_candidates, full.borrow_candidates, "{source}");
            assert_eq!(fast.access_candidates, full.access_candidates, "{source}");
            assert_eq!(fast.scalar_placements, full.scalar_placements, "{source}");
            if source == OBSERVED_AND_DISCARDED_ADDRESS {
                use super::super::ownership_resources::ScalarPlacement::{NeedsStorageProof, ValueOnly};
                assert_eq!(fast.scalar_placements, [ValueOnly, NeedsStorageProof, NeedsStorageProof]);
            }
        }
    }

    #[test]
    fn replacement_call_preserves_the_saved_null_separately_from_the_live_result() {
        use super::super::{CoreOperationId, SemanticInvocationTarget};
        let (prepared, root) = prepare(r#"
struct Packet { u8 pad; u8 value; }
*u8() make = fn {
    Packet packet = { .pad = 2; .value = 7; };
    &packet.value
};
u8() inspect = fn {
    *u8 item = null;
    *u8 before = (item = make());
    if (before != null) { core.system_panic(); };
    if (item != null) { *item } else { 0 }
};
"#);
        let facts = lower_local_origins(&mut prepared.semantic_queries(), &root).expect("prepared receiver");
        let [current, previous] = facts.bindings.as_slice() else { panic!("expected both reference slots"); };
        let [received] = facts.call_loans.as_slice() else { panic!("one reference from make"); };
        let panic_site = facts.calls.iter().find(|row|
            row.invocation.call.target == SemanticInvocationTarget::Core(CoreOperationId::SystemPanic))
            .expect("authored nonreturn branch");
        let solver = Origins::new(&facts.graph);
        let at = panic_site.point;
        assert!(solver.is_reachable(at), "without a runtime edge receipt this branch is still in the graph");
        let origin = |site: &BindingSite| facts.keys[&OriginKey::Slot(site.storage.clone())];
        assert!(solver.always_resolved_by(at, origin(previous), &HashSet::new(), Some(&facts.authored_null_values)));
        assert!(solver.always_carried_by(at, origin(current), &HashSet::from([received.loan])));
        let terminal = facts.terminal.expect("panic terminal");
        assert!(facts.topology().reachable_avoiding(at, terminal, &[current.lexical_exit.unwrap()]));
    }

    #[test]
    fn assignment_expression_result_keeps_the_previous_reference() {
        let (facts, point, origin) = borrow_probe(r#"
u8() inspect = fn {
    u8 first = 4;
    u8 second = 5;
    *u8 alias = &first;
    *u8 previous = (alias = &second);
    *previous
};
"#);
        let [earlier, replacement] = facts.sites.as_slice() else { panic!("expected both shared references"); };
        let mut solver = Origins::new(&facts.graph);
        assert_eq!(solver.resolve_live(Candidate { point, origin, loan: earlier.loan }),
            OriginVerdict::ReachesPoint);
        assert_ne!(solver.resolve_live(Candidate { point, origin, loan: replacement.loan }),
            OriginVerdict::ReachesPoint);
    }

    #[test]
    fn swapping_two_valid_shared_references_uses_the_prior_group() {
        let (facts, point, origin) = borrow_probe(r#"
u8() inspect = fn {
    u8 first = 4;
    u8 second = 5;
    *u8 left = &first;
    *u8 right = &second;
    left, right = right, left;
    *left
};
"#);
        let snapshots = facts.places.iter().filter(|row| row.intent == AccessIntent::Snapshot)
            .map(|row| row.point).collect::<Vec<_>>();
        let writes = facts.places.iter().filter(|row| row.intent == AccessIntent::Write)
            .map(|row| row.point).collect::<Vec<_>>();
        let [SemanticFlowPoint::PreviousValues(SemanticAssignmentSite::Block { block, item }), second_sample]
            = snapshots.as_slice() else { panic!("expected two prior values"); };
        assert_eq!(second_sample, &snapshots[0]);
        assert_eq!(writes, vec![SemanticFlowPoint::Install { block: *block, item: *item }; 2]);
        let observations = observe_body(&facts, |_, _, _| IndexRelation::Unknown);
        assert!(observations.access_candidates.is_empty());
        assert!(observations.resources.is_empty());
        let [first, second] = facts.sites.as_slice() else { panic!("expected two births"); };
        let mut pass = Origins::new(&facts.graph);
        assert_eq!(pass.resolve_live(Candidate { point, origin, loan: first.loan }), OriginVerdict::NotAtPoint);
        assert_eq!(pass.resolve_live(Candidate { point, origin, loan: second.loan }), OriginVerdict::ReachesPoint);
    }
}
