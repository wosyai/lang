//! Typed place construction for the Ownership consumer of Prepare.
//! No authored names, source spans or backend representations are used to
//! re-resolve a place. All semantic reads participate in the caller's receipt.

use super::{
    CopyPolicy, CoreOperationId, ScalarReferenceMutability, SemanticAllocatorProtocol, SemanticAssignment, SemanticAssignmentSite, SemanticBindingInstall, SemanticCaptureFact, SemanticConstant,
    SemanticClosureSite, SemanticExecutionAddress, SemanticFact, SemanticLexicalRoot,
    SemanticFlow, SemanticFlowEdge, SemanticFlowGuard, SemanticFlowPoint, SemanticInvocation,
    SemanticInvocationTarget, SemanticLookup, SemanticMaterialization, SemanticNode,
    SemanticNominalId, SemanticNominalKind,
    SemanticOperandRole, SemanticOperation, SemanticProjection, SemanticQuery, SemanticQuerySession,
    SemanticStorageFact, SemanticType,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum PlaceRoot {
    Storage(SemanticStorageFact),
    Captured(SemanticCaptureFact),
    CheckedReference { value: SemanticNode, ty: SemanticType },
    RawPointer { value: SemanticNode, ty: SemanticType },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum PlaceStep {
    Field(SemanticProjection),
    Index {
        operand: SemanticNode,
        ty: SemanticType,
        constant: Option<SemanticConstant>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct PreparedPlace {
    pub(super) owner: SemanticExecutionAddress,
    pub(super) root: PlaceRoot,
    pub(super) steps: Vec<PlaceStep>,
    pub(super) ty: SemanticType,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum MissingPlaceFact {
    Absent,
    Ambiguous,
    Unavailable,
    InvalidShape,
}

pub(super) fn read(session: &mut SemanticQuerySession<'_>, query: SemanticQuery) -> Result<SemanticFact, MissingPlaceFact> {
    match session.read(query) {
        SemanticLookup::Found(value) => Ok(value),
        SemanticLookup::Absent => Err(MissingPlaceFact::Absent),
        SemanticLookup::AmbiguousModule => Err(MissingPlaceFact::Ambiguous),
        SemanticLookup::Unavailable => Err(MissingPlaceFact::Unavailable),
    }
}

fn child(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    parent: SemanticNode,
    role: SemanticOperandRole,
) -> Result<SemanticNode, MissingPlaceFact> {
    let SemanticFact::Operands(operands) = read(session, SemanticQuery::Operands { root: root.clone(), parent })? else {
        return Err(MissingPlaceFact::InvalidShape);
    };
    let mut matches = operands.into_iter().filter(|operand| operand.role == role);
    let value = matches.next().ok_or(MissingPlaceFact::InvalidShape)?.child;
    if matches.next().is_some() {
        return Err(MissingPlaceFact::InvalidShape);
    }
    Ok(value)
}

pub(super) fn operation(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    ordinal: usize,
) -> Result<(SemanticOperation, SemanticType, Option<SemanticConstant>), MissingPlaceFact> {
    let SemanticFact::Operation { operation, ty, constant } =
        read(session, SemanticQuery::Operation { root: root.clone(), ordinal })?
    else {
        return Err(MissingPlaceFact::InvalidShape);
    };
    Ok((operation, ty, constant))
}

/// Recognize only a prepared, directly authored comparison of a whole
/// checked address with the null storage fact. No result is inferred for
/// arbitrary pointer values, projected addresses, or unresolved storage.
pub(super) fn whole_address_null_condition(
    session: &mut SemanticQuerySession<'_>, root: &SemanticExecutionAddress, condition: usize,
) -> Result<Option<(usize, bool)>, MissingPlaceFact> {
    use super::BinaryOperator;
    let (op, _, _) = operation(session, root, condition)?;
    let equals_null = match op {
        SemanticOperation::Binary(BinaryOperator::Equal) => true,
        SemanticOperation::Binary(BinaryOperator::NotEqual) => false,
        _ => return Ok(None),
    };
    let parent = SemanticNode::Expression(condition);
    let left = child(session, root, parent, SemanticOperandRole::BinaryLeft)?;
    let right = child(session, root, parent, SemanticOperandRole::BinaryRight)?;
    let (SemanticNode::Expression(left), SemanticNode::Expression(right)) = (left, right)
        else { return Ok(None); };
    for (address, other) in [(left, right), (right, left)] {
        if !matches!(operation(session, root, address)?.0, SemanticOperation::CheckedAddress(_))
            || !matches!(operation(session, root, other)?.0, SemanticOperation::ReadName)
        {
            continue;
        }
        if matches!(session.read(SemanticQuery::Storage { root: root.clone(), ordinal: other }),
            SemanticLookup::Found(SemanticFact::Storage(SemanticStorageFact::Null)))
        {
            return Ok(Some((address, equals_null)));
        }
    }
    Ok(None)
}

/// Resolve one typed place into an ordered structural path. An unavailable
/// fact is not a verdict, and absence is not a substitute for a missing base.
pub(super) fn prepare_place(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    ordinal: usize,
) -> Result<PreparedPlace, MissingPlaceFact> {
    let (mut tag, ty, _) = operation(session, root, ordinal)?;
    let mut current = ordinal;
    let mut steps = Vec::new();
    let mut visited = std::collections::BTreeSet::new();
    let resolved_root = loop {
        if !visited.insert(current) {
            return Err(MissingPlaceFact::InvalidShape);
        }
        let node = SemanticNode::Place(current);
        match tag {
            SemanticOperation::NamedPlace => {
                let SemanticFact::Storage(storage) = read(session, SemanticQuery::Storage {
                    root: root.clone(),
                    ordinal: current,
                })? else {
                    return Err(MissingPlaceFact::InvalidShape);
                };
                break canonical_storage(session, root, storage)?;
            }
            SemanticOperation::IndirectPlace { .. } => {
                let value @ SemanticNode::Expression(pointer) = child(
                    session, root, node, SemanticOperandRole::DereferencePointer,
                )? else {
                    return Err(MissingPlaceFact::InvalidShape);
                };
                let (_, ty, _) = operation(session, root, pointer)?;
                break match ty {
                    SemanticType::CheckedReference { .. } => PlaceRoot::CheckedReference { value, ty },
                    SemanticType::RawPointer(_) => PlaceRoot::RawPointer { value, ty },
                    _ => return Err(MissingPlaceFact::InvalidShape),
                };
            }
            SemanticOperation::FieldPlace => {
                let SemanticFact::Projection(field @ SemanticProjection::Field { .. }) = read(session,
                    SemanticQuery::Projection { root: root.clone(), ordinal: current },
                )? else {
                    return Err(MissingPlaceFact::InvalidShape);
                };
                steps.push(PlaceStep::Field(field));
            }
            SemanticOperation::IndexedPlace => {
                let operand @ SemanticNode::Expression(index) =
                    child(session, root, node, SemanticOperandRole::PlaceIndex)?
                else {
                    return Err(MissingPlaceFact::InvalidShape);
                };
                let (_, ty, constant) = operation(session, root, index)?;
                steps.push(PlaceStep::Index { operand, ty, constant });
            }
            _ => return Err(MissingPlaceFact::InvalidShape),
        }
        let SemanticNode::Place(base) = child(session, root, node, SemanticOperandRole::PlaceBase)? else {
            return Err(MissingPlaceFact::InvalidShape);
        };
        current = base;
        (tag, _, _) = operation(session, root, current)?;
    };
    steps.reverse();
    Ok(PreparedPlace { owner: root.clone(), root: resolved_root, steps, ty })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum IndexRelation {
    Same,
    Distinct,
    Unknown,
}

/// The two index values were frozen at these evaluation sites. The
/// observation context may be a later join, a write, or an access.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct IndexComparison<P> {
    pub(super) at: P,
    pub(super) left: (P, SemanticNode),
    pub(super) right: (P, SemanticNode),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum PlaceRelation {
    Equal,
    AncestorOverlap,
    Disjoint,
    Unknown,
}

/// Compare direct storage shapes at the point of a request. Dereference
/// origins and capture bindings must be resolved to their actual referents
/// before the solver can use this result to exclude a candidate conflict.
pub(super) fn relate_direct_places(
    left: &PreparedPlace,
    right: &PreparedPlace,
    mut indexes: impl FnMut(SemanticNode, SemanticNode) -> IndexRelation,
) -> PlaceRelation {
    use PlaceRelation as Relation;
    use SemanticStorageFact as Storage;
    let (PlaceRoot::Storage(left_root), PlaceRoot::Storage(right_root)) = (&left.root, &right.root)
    else {
        return Relation::Unknown;
    };
    let only_storage_slots = left.steps.is_empty() && right.steps.is_empty();
    let root_relation = match (left_root, right_root) {
        (Storage::Module(a), Storage::Module(b)) => Some(a == b),
        (Storage::Local(a), Storage::Local(b)) if left.owner == right.owner => Some(a == b),
        (Storage::Local(_), Storage::Module(_)) | (Storage::Module(_), Storage::Local(_)) =>
            Some(false),
        // The current contract has not traced these bindings to a single
        // activation or captured outer storage cell.
        _ => None,
    };
    match root_relation {
        Some(true) => {}
        Some(false) if only_storage_slots => return Relation::Disjoint,
        // Distinct slots can lead to the same backing. The transfer/loan
        // engine, not this structural operation, resolves that ownership.
        Some(false) | None => return Relation::Unknown,
    }
    let mut unknown = false;
    for (l, r) in left.steps.iter().zip(&right.steps) {
        let compared = match (l, r) {
            (PlaceStep::Field(SemanticProjection::Field {
                owner: a_owner, name: a_name, bits: a_bits, raw_receiver: false,
            }), PlaceStep::Field(SemanticProjection::Field {
                owner: b_owner, name: b_name, bits: b_bits, raw_receiver: false,
            })) if a_owner == b_owner => {
                if a_name == b_name {
                    IndexRelation::Same
                } else if a_bits.is_none() && b_bits.is_none() {
                    IndexRelation::Distinct
                } else {
                    IndexRelation::Unknown
                }
            }
            (PlaceStep::Index { constant: Some(SemanticConstant::Integer(a)), .. },
             PlaceStep::Index { constant: Some(SemanticConstant::Integer(b)), .. }) => {
                if a == b { IndexRelation::Same } else { IndexRelation::Distinct }
            }
            (PlaceStep::Index { operand: a, .. }, PlaceStep::Index { operand: b, .. })
                if left.owner == right.owner => indexes(*a, *b),
            // Different opaque projection kinds cannot be used as a proof
            // of layout disjointness.
            _ => return Relation::Unknown,
        };
        match compared {
            IndexRelation::Same => {}
            IndexRelation::Distinct => return Relation::Disjoint,
            IndexRelation::Unknown => unknown = true,
        }
    }
    if unknown {
        Relation::Unknown
    } else if left.steps.len() == right.steps.len() {
        Relation::Equal
    } else {
        Relation::AncestorOverlap
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum AccessIntent {
    Observe,
    Snapshot,
    Write,
    Borrow(ScalarReferenceMutability),
    ExposeRawAddress,
    CallThroughPlace,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AccessOccurrence {
    pub(super) point: SemanticFlowPoint,
    pub(super) intent: AccessIntent,
    pub(super) place: PreparedPlace,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CallOccurrence {
    pub(super) selection: SemanticFlowPoint,
    pub(super) execution: SemanticFlowPoint,
    pub(super) call: SemanticInvocation,
    pub(super) arguments: Vec<(usize, SemanticNode)>,
}

/// Mechanical operations on the resource or region represented by the
/// exact prepared operands. These are not verdicts about which resource is
/// reachable or whether the effect is allowed at this point.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ResourceIntent {
    AllocateRaw { size: SemanticNode, align: SemanticNode, region: SemanticNode },
    ReleaseChecked { reference: SemanticNode },
    ReleaseRaw { pointer: SemanticNode, region: SemanticNode },
    ReleaseAll { allocator: SemanticNode },
    Invalidate { reference: SemanticNode },
    Rebind { reference: SemanticNode, backing: SemanticNode, length: SemanticNode },
}

impl CallOccurrence {
    pub(super) fn resource_intent(&self) -> Result<Option<ResourceIntent>, MissingPlaceFact> {
        use CoreOperationId as Core;
        use ResourceIntent as Intent;
        let SemanticInvocationTarget::Core(core) = self.call.target else {
            return Ok(None);
        };
        // Call selection precedes these operands; the action belongs to
        // execution after all authored argument values exist.
        let declared = match &self.arguments[..] {
            [(0, a), (1, b), (2, c)] => match core {
                Core::Alloc => Intent::AllocateRaw { size: *a, align: *b, region: *c },
                Core::Rebind => Intent::Rebind { reference: *a, backing: *b, length: *c },
                _ => return ordinary_core(core),
            },
            [(0, a), (1, b)] => match core {
                Core::Free => Intent::ReleaseRaw { pointer: *a, region: *b },
                _ => return ordinary_core(core),
            },
            [(0, a)] => match core {
                Core::Free => Intent::ReleaseChecked { reference: *a },
                Core::FreeAll => Intent::ReleaseAll { allocator: *a },
                Core::Invalidate => Intent::Invalidate { reference: *a },
                _ => return ordinary_core(core),
            },
            _ => return ordinary_core(core),
        };
        Ok(Some(declared))
    }
}

fn ordinary_core(core: CoreOperationId) -> Result<Option<ResourceIntent>, MissingPlaceFact> {
    use CoreOperationId as Core;
    if matches!(core, Core::Alloc | Core::Free | Core::FreeAll | Core::Invalidate | Core::Rebind) {
        Err(MissingPlaceFact::InvalidShape)
    } else {
        Ok(None)
    }
}

/// Materialization in source flow, with both original edges. A resource may
/// become owned on the success edge; the failure edge is not an acquisition.
/// Retain the exact binding receiver data separately for alias/escape work.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct FallibleMaterialization {
    pub(super) binding: SemanticFlowPoint,
    pub(super) success: SemanticFlowEdge,
    pub(super) failure: SemanticFlowEdge,
}

fn fallible_materializations(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    flow: &SemanticFlow,
    bindings: &[(SemanticFlowPoint, SemanticBindingInstall)],
) -> Result<Vec<FallibleMaterialization>, MissingPlaceFact> {
    let mut outcomes = std::collections::HashMap::<_, (Option<_>, Option<_>)>::new();
    for &edge in &flow.edges {
        let SemanticFlowGuard::Materialized { success } = edge.guard else { continue; };
        let branches = outcomes.entry(edge.from).or_default();
        let slot = if success { &mut branches.0 } else { &mut branches.1 };
        if slot.replace(edge).is_some() {
            return Err(MissingPlaceFact::InvalidShape);
        }
    }
    let mut materializations = Vec::new();
    for &(binding, ref installed) in bindings {
        let SemanticFlowPoint::Install { block, item } = binding else {
            return Err(MissingPlaceFact::InvalidShape);
        };
        let attempt = match installed.materialization {
            SemanticMaterialization::Infallible => continue,
            SemanticMaterialization::BeforeInitializer =>
                SemanticFlowPoint::MaterializeBinding { block, item },
            SemanticMaterialization::GeneratedArray => {
                let owner = SemanticNode::Block(block);
                let SemanticNode::Expression(occurrence) = child(session, root, owner,
                    SemanticOperandRole::BindingRoot { item, output: 0 })? else {
                    return Err(MissingPlaceFact::InvalidShape);
                };
                SemanticFlowPoint::MaterializeGenerator { occurrence }
            }
        };
        let Some((Some(success), Some(failure))) = outcomes.remove(&attempt) else {
            return Err(MissingPlaceFact::InvalidShape);
        };
        materializations.push(FallibleMaterialization { binding, success, failure });
    }
    Ok(materializations)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AllocatorSelection {
    pub(super) operand: SemanticNode,
    pub(super) storage: Option<PlaceRoot>,
    pub(super) projection: Option<SemanticProjection>,
    pub(super) protocol: SemanticAllocatorProtocol,
    pub(super) via_checked_reference: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum QualifiedReceiver {
    Binding { install: SemanticFlowPoint, position: usize, storage: SemanticStorageFact },
    Field { construction: SemanticFlowPoint, field: SemanticProjection },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AllocationQualifier {
    pub(super) receiver: QualifiedReceiver,
    pub(super) allocator: AllocatorSelection,
}

fn allocator_at(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    operand: SemanticNode,
    require_named: bool,
) -> Result<AllocatorSelection, MissingPlaceFact> {
    let SemanticNode::Expression(ordinal) = operand else { return Err(MissingPlaceFact::InvalidShape); };
    let (tag, ty, _) = operation(session, root, ordinal)?;
    let (instance, via_checked_reference) = match &ty {
        SemanticType::CheckedReference { inner, .. } => (inner.as_ref(), true),
        ordinary => (ordinary, false),
    };
    let SemanticType::Struct { module, name } = instance else { return Err(MissingPlaceFact::InvalidShape); };
    let key = SemanticNominalId { module: module.clone(), name: name.clone(), kind: SemanticNominalKind::Struct };
    let SemanticFact::AllocatorProtocol(protocol) = read(session, SemanticQuery::AllocatorProtocol(key))?
    else {
        return Err(MissingPlaceFact::InvalidShape);
    };
    let storage = match session.read(SemanticQuery::Storage { root: root.clone(), ordinal }) {
        SemanticLookup::Found(SemanticFact::Storage(storage)) =>
            Some(canonical_storage(session, root, storage)?),
        SemanticLookup::Absent | SemanticLookup::Unavailable if !require_named => None,
        SemanticLookup::Absent => return Err(MissingPlaceFact::Absent),
        SemanticLookup::Unavailable => return Err(MissingPlaceFact::Unavailable),
        SemanticLookup::AmbiguousModule => return Err(MissingPlaceFact::Ambiguous),
        _ => return Err(MissingPlaceFact::InvalidShape),
    };
    let projection = if matches!(tag, SemanticOperation::ReadMember | SemanticOperation::ProjectField) {
        projected_member(session, root, ordinal)?
    } else { None };
    Ok(AllocatorSelection { operand, storage, projection, protocol, via_checked_reference })
}

fn canonical_storage(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    storage: SemanticStorageFact,
) -> Result<PlaceRoot, MissingPlaceFact> {
    match storage {
        SemanticStorageFact::Capture { slot } => {
            let SemanticFact::Capture(capture) = read(session, SemanticQuery::Capture { root: root.clone(), slot })?
            else {
                return Err(MissingPlaceFact::InvalidShape);
            };
            Ok(PlaceRoot::Captured(capture))
        }
        storage => Ok(PlaceRoot::Storage(storage)),
    }
}

fn field_qualifiers(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    node: SemanticNode,
) -> Result<Vec<AllocationQualifier>, MissingPlaceFact> {
    let SemanticFact::Operands(operands) = read(session, SemanticQuery::Operands { root: root.clone(), parent: node })?
    else {
        return Err(MissingPlaceFact::InvalidShape);
    };
    let members = operands.iter().filter_map(|member| match member.role {
        SemanticOperandRole::AggregateField(index) => Some((index, member.child)),
        _ => None,
    }).collect::<std::collections::BTreeMap<_, _>>();
    operands.into_iter().filter_map(|operand| match operand.role {
        SemanticOperandRole::AggregateFieldAllocator(index) => Some((index, operand.child)),
        _ => None,
    }).map(|(index, operand)| {
        let Some(SemanticNode::Expression(value)) = members.get(&index) else {
            return Err(MissingPlaceFact::InvalidShape);
        };
        let SemanticFact::Projection(field @ SemanticProjection::Field { .. }) =
            read(session, SemanticQuery::LiteralField { root: root.clone(), ordinal: *value })?
        else {
            return Err(MissingPlaceFact::InvalidShape);
        };
        let allocator = allocator_at(session, root, operand, true)?;
        Ok(AllocationQualifier {
            receiver: QualifiedReceiver::Field { construction: SemanticFlowPoint::Execute(node), field },
            allocator,
        })
    }).collect()
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ValueSource {
    Named(PlaceRoot),
    Place(PreparedPlace),
    Projection { receiver: SemanticNode, projection: SemanticProjection },
    /// A value is resolved and typed, but not a source address. The
    /// consumer cannot treat it as empty ownership.
    Evaluation,
    UnresolvedStorage,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ValueTransport {
    pub(super) occurrence: usize,
    pub(super) point: SemanticFlowPoint,
    pub(super) source: ValueSource,
    pub(super) ty: SemanticType,
    pub(super) policy: CopyPolicy,
}

pub(super) fn projected_member(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    ordinal: usize,
) -> Result<Option<SemanticProjection>, MissingPlaceFact> {
    match session.read(SemanticQuery::ValueProjection { root: root.clone(), ordinal }) {
        SemanticLookup::Found(SemanticFact::Projection(projection)) => Ok(Some(projection)),
        SemanticLookup::Absent | SemanticLookup::Unavailable => Ok(None),
        SemanticLookup::AmbiguousModule => Err(MissingPlaceFact::Ambiguous),
        _ => Err(MissingPlaceFact::InvalidShape),
    }
}

fn inspect_value_transport(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    ordinal: usize,
    tag: SemanticOperation,
    ty: &SemanticType,
) -> Result<Option<ValueTransport>, MissingPlaceFact> {
    let node = SemanticNode::Expression(ordinal);
    let source = match tag {
        SemanticOperation::ReadName | SemanticOperation::ReadMember => {
            let projection = if tag == SemanticOperation::ReadMember {
                projected_member(session, root, ordinal)?
            } else { None };
            match (projection, session.read(SemanticQuery::Storage { root: root.clone(), ordinal })) {
                (Some(field @ SemanticProjection::Field { raw_receiver: false, .. }),
                 SemanticLookup::Found(SemanticFact::Storage(storage))) => {
                    ValueSource::Place(PreparedPlace { owner: root.clone(),
                        root: canonical_storage(session, root, storage)?,
                        steps: vec![PlaceStep::Field(field)], ty: ty.clone(),
                    })
                }
                (_, SemanticLookup::AmbiguousModule) => return Err(MissingPlaceFact::Ambiguous),
                (Some(SemanticProjection::Field { .. }), _) => ValueSource::UnresolvedStorage,
                (Some(_), _) | (None, SemanticLookup::Absent) => ValueSource::Evaluation,
                (None, SemanticLookup::Found(SemanticFact::Storage(storage))) =>
                    ValueSource::Named(canonical_storage(session, root, storage)?),
                (None, SemanticLookup::Unavailable) => ValueSource::UnresolvedStorage,
                _ => return Err(MissingPlaceFact::InvalidShape),
            }
        }
        SemanticOperation::LoadPlace | SemanticOperation::LoadIndexedPlace => {
            let SemanticNode::Place(place) = child(session, root, node, SemanticOperandRole::ExpressionPlace)?
            else { return Err(MissingPlaceFact::InvalidShape); };
            ValueSource::Place(prepare_place(session, root, place)?)
        }
        SemanticOperation::ProjectField => {
            let receiver = child(session, root, node, SemanticOperandRole::ValueFieldReceiver)?;
            let SemanticFact::Projection(projection) = read(session, SemanticQuery::ValueProjection {
                root: root.clone(), ordinal,
            })? else { return Err(MissingPlaceFact::InvalidShape); };
            ValueSource::Projection { receiver, projection }
        }
        _ => return Ok(None),
    };
    let SemanticFact::TransferPolicy(policy) = read(session, SemanticQuery::TransferPolicy {
        root: root.clone(), ordinal,
    })? else { return Err(MissingPlaceFact::InvalidShape); };
    Ok(Some(ValueTransport { occurrence: ordinal, point: SemanticFlowPoint::Execute(node),
        source, ty: ty.clone(), policy }))
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ClosureConstruction {
    pub(super) site: SemanticClosureSite,
    pub(super) point: SemanticFlowPoint,
    pub(super) invocation_root: SemanticExecutionAddress,
    pub(super) cells: Vec<SemanticCaptureFact>,
}

pub(super) fn closure_constructions(
    session: &mut SemanticQuerySession<'_>,
    parent: &SemanticExecutionAddress,
) -> Result<Vec<ClosureConstruction>, MissingPlaceFact> {
    closure_constructions_where(session, parent, |_| true)
}

fn closure_constructions_where(
    session: &mut SemanticQuerySession<'_>, parent: &SemanticExecutionAddress,
    reachable: impl Fn(SemanticFlowPoint) -> bool,
) -> Result<Vec<ClosureConstruction>, MissingPlaceFact> {
    use SemanticExecutionAddress as Address;
    let SemanticFact::ClosureSites(sites) = read(session, SemanticQuery::ClosureSites(parent.clone()))?
    else { return Err(MissingPlaceFact::InvalidShape); };
    let (outer, prefix) = match parent {
        Address::Callable(id) => (SemanticLexicalRoot::Callable(id.clone()), &[][..]),
        Address::ModuleInitialization(id) => (SemanticLexicalRoot::ModuleInitialization(id.clone()), &[][..]),
        Address::Closure { root, path } => (root.clone(), path.as_slice()),
    };
    sites.into_iter().filter_map(|site| {
        let point = match site {
            SemanticClosureSite::LocalFunction { block, item } => SemanticFlowPoint::Item { block, item },
            SemanticClosureSite::Literal { occurrence } =>
                SemanticFlowPoint::Execute(SemanticNode::Expression(occurrence)),
        };
        reachable(point).then_some((site, point))
    }).map(|(site, point)| {
        let mut path = prefix.to_vec();
        path.push(site);
        let invocation_root = Address::Closure { root: outer.clone(), path };
        let SemanticFact::ClosureCaptures(cells) = read(session, SemanticQuery::ClosureCaptures(invocation_root.clone()))?
        else { return Err(MissingPlaceFact::InvalidShape); };
        Ok(ClosureConstruction { site, point, invocation_root, cells })
    }).collect()
}

/// Layout-only shape: no checked references, descriptors, or runtime extent.
pub(super) fn fixed_scalar_array(ty: &SemanticType) -> bool {
    let SemanticType::Array { element: mut_element, .. } = ty else { return false; };
    let mut element = mut_element.as_ref();
    while let SemanticType::Array { element: next, .. } = element { element = next; }
    matches!(element, SemanticType::Primitive(_))
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct PreparedAccesses {
    pub(super) flow: SemanticFlow,
    pub(super) places: Vec<AccessOccurrence>,
    pub(super) calls: Vec<CallOccurrence>,
    pub(super) value_sources: Vec<ValueTransport>,
    pub(super) local_value_results: Vec<usize>,
    pub(super) resource_intents: Vec<(SemanticFlowPoint, ResourceIntent)>,
    pub(super) region_releases: Vec<(SemanticFlowPoint, AllocatorSelection)>,
    pub(super) block_assignments: Vec<AssignmentOccurrence>,
    pub(super) expression_assignments: Vec<ExpressionAssignment>,
    pub(super) aggregate_inputs: Vec<AggregateInput>,
    pub(super) closures: Vec<ClosureConstruction>,
    pub(super) bindings: Vec<(SemanticFlowPoint, SemanticBindingInstall)>,
    pub(super) fallible_materializations: Vec<FallibleMaterialization>,
    pub(super) qualifiers: Vec<AllocationQualifier>,
    pub(super) constructed_structs: std::collections::BTreeSet<usize>,
}

/// The lifetime window of an authored destination, not evidence an
/// allocation was needed or that an owner still occupies it at scope exit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BindingWindow<'a> {
    pub(super) block: usize,
    pub(super) item: usize,
    pub(super) receiver: &'a super::SemanticBindingReceiver,
    pub(super) initialization: &'a super::SemanticBindingStep,
    pub(super) install: SemanticFlowPoint,
    pub(super) scope_exit: Option<SemanticFlowPoint>,
    pub(super) attempt: Option<&'a FallibleMaterialization>,
    pub(super) allocator: Option<&'a AllocatorSelection>,
}

impl PreparedAccesses {
    pub(super) fn binding_windows(&self) -> Result<Vec<BindingWindow<'_>>, MissingPlaceFact> {
        let attempts = self.fallible_materializations.iter().map(|row| (row.binding, row))
            .collect::<std::collections::HashMap<_, _>>();
        let selectors = self.qualifiers.iter().filter_map(|row| match &row.receiver {
            QualifiedReceiver::Binding { install, position, .. } => Some(((*install, *position), &row.allocator)),
            QualifiedReceiver::Field { .. } => None,
        }).collect::<std::collections::HashMap<_, _>>();

        let mut windows = Vec::new();
        for &(install, ref binding) in &self.bindings {
            let SemanticFlowPoint::Install { block, item } = install else {
                return Err(MissingPlaceFact::InvalidShape);
            };
            let attempt = attempts.get(&install).copied();
            if (binding.materialization != SemanticMaterialization::Infallible) != attempt.is_some() {
                return Err(MissingPlaceFact::InvalidShape);
            }
            for receiver in &binding.receivers {
                let scope_exit = match receiver.storage {
                    SemanticStorageFact::Local(_) => Some(SemanticFlowPoint::Leave(SemanticNode::Block(block))),
                    // Leaving startup does not end the module slot lifetime.
                    SemanticStorageFact::Module(_) => None,
                    _ => return Err(MissingPlaceFact::InvalidShape),
                };
                let allocator = selectors.get(&(install, receiver.position)).copied();
                if receiver.allocator.is_some() != allocator.is_some() {
                    return Err(MissingPlaceFact::InvalidShape);
                }
                windows.push(BindingWindow {
                    block, item, receiver, initialization: &binding.initialization,
                    install, scope_exit, attempt, allocator,
                });
            }
        }
        Ok(windows)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct AggregateInput {
    pub(super) producer: usize,
    pub(super) consumer: usize,
    pub(super) member: SemanticOperandRole,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ExpressionAssignment {
    pub(super) occurrence: usize,
    pub(super) compound: Option<super::BinaryOperator>,
    pub(super) previous: SemanticFlowPoint,
    pub(super) install: SemanticFlowPoint,
    pub(super) destinations: Vec<PreparedPlace>,
    pub(super) replacements: Vec<(usize, usize)>,
    pub(super) discarded: Vec<(usize, usize)>,
}

fn prepare_expression_assignment(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    occurrence: usize,
    compound: Option<super::BinaryOperator>,
) -> Result<ExpressionAssignment, MissingPlaceFact> {
    let node = SemanticNode::Expression(occurrence);
    let SemanticFact::ExpressionAssignment(assignment) = read(session, SemanticQuery::ExpressionAssignment {
        root: root.clone(), ordinal: occurrence,
    })? else { return Err(MissingPlaceFact::InvalidShape); };
    if !assignment.unresolved_producer_arities.is_empty() { return Err(MissingPlaceFact::Unavailable); }
    if assignment.compound != compound || assignment.outputs.len() != assignment.destinations.len() {
        return Err(MissingPlaceFact::InvalidShape);
    }
    let destinations = assignment.destinations.iter().map(|&ordinal| prepare_place(session, root, ordinal))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(ExpressionAssignment {
        occurrence, compound,
        previous: SemanticFlowPoint::PreviousValues(SemanticAssignmentSite::Expression { occurrence }),
        install: SemanticFlowPoint::Execute(node),
        destinations,
        replacements: assignment.outputs,
        discarded: assignment.discarded_outputs,
    })
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AssignmentOccurrence {
    pub(super) previous: SemanticFlowPoint,
    pub(super) install: SemanticFlowPoint,
    pub(super) evaluations: SemanticAssignment,
    pub(super) destinations: Vec<PreparedPlace>,
}

fn prepare_assignment(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    block: usize,
    item: usize,
) -> Result<AssignmentOccurrence, MissingPlaceFact> {
    let SemanticFact::AssignmentGroup(evaluations) = read(session, SemanticQuery::AssignmentGroup {
        root: root.clone(), block, item,
    })? else {
        return Err(MissingPlaceFact::InvalidShape);
    };
    if !evaluations.unresolved_producer_arities.is_empty() { return Err(MissingPlaceFact::Unavailable); }
    let destinations = evaluations.destinations.iter().map(|&ordinal| prepare_place(session, root, ordinal))
        .collect::<Result<_, _>>()?;
    Ok(AssignmentOccurrence {
        previous: SemanticFlowPoint::PreviousValues(SemanticAssignmentSite::Block { block, item }),
        install: SemanticFlowPoint::Install { block, item },
        evaluations,
        destinations,
    })
}

fn prepare_call(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    ordinal: usize,
) -> Result<CallOccurrence, MissingPlaceFact> {
    let node = SemanticNode::Expression(ordinal);
    let SemanticFact::Invocation(call) = read(session, SemanticQuery::Invocation {
        root: root.clone(), ordinal,
    })? else {
        return Err(MissingPlaceFact::InvalidShape);
    };
    let SemanticFact::Operands(operands) = read(session, SemanticQuery::Operands {
        root: root.clone(), parent: node,
    })? else {
        return Err(MissingPlaceFact::InvalidShape);
    };
    let mut arguments = Vec::new();
    for operand in operands {
        if let SemanticOperandRole::CallArgument(position) = operand.role {
            arguments.push((position, operand.child));
        }
    }
    arguments.sort_unstable_by_key(|(position, _)| *position);
    if arguments.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err(MissingPlaceFact::InvalidShape);
    }
    Ok(CallOccurrence {
        selection: SemanticFlowPoint::SelectInvocation { occurrence: ordinal },
        execution: SemanticFlowPoint::Execute(node),
        call,
        arguments,
    })
}

/// Project only structurally executable points before making effect
/// queries. In particular, a comptime recipe may share the enclosing
/// occurrence numbering without being part of runtime execution. Keep
/// the original prepared edge identities and ordering; do not infer
/// that an authored Boolean or match alternative is infeasible here.
fn restrict_to_runtime_entry(
    mut flow: SemanticFlow,
) -> (SemanticFlow, std::collections::HashSet<SemanticFlowPoint>) {
    use std::collections::{HashMap, HashSet};
    let mut successors = HashMap::<_, Vec<_>>::new();
    for edge in &flow.edges {
        successors.entry(edge.from).or_default().push(edge.to);
    }
    let mut runtime = HashSet::from([flow.entry]);
    let mut work = vec![flow.entry];
    while let Some(point) = work.pop() {
        if let Some(targets) = successors.get(&point) {
            for &target in targets {
                if runtime.insert(target) { work.push(target); }
            }
        }
    }
    flow.edges.retain(|edge| runtime.contains(&edge.from));
    (flow, runtime)
}

/// Collect the place-based operations that evaluate at an actual CFG point.
/// A checked address is an intent, not an issuance: the allocation state
/// may resolve the value to null on this path. Assignment writes belong to
/// installation, not the earlier computation of their destination.
pub(super) fn place_accesses(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
) -> Result<PreparedAccesses, MissingPlaceFact> {
    let SemanticFact::Flow(flow) = read(session, SemanticQuery::Flow(root.clone()))? else {
        return Err(MissingPlaceFact::InvalidShape);
    };
    let (flow, runtime_points) = restrict_to_runtime_entry(flow);
    let ordinals = flow.edges.iter().flat_map(|edge| [edge.from, edge.to]).filter_map(|point| {
        match point {
            SemanticFlowPoint::Execute(SemanticNode::Expression(ordinal))
            | SemanticFlowPoint::SelectInvocation { occurrence: ordinal } => Some(ordinal),
            _ => None,
        }
    }).collect::<std::collections::BTreeSet<_>>();
    let mut places = Vec::new();
    let mut calls = Vec::new();
    let mut value_sources = Vec::new();
    let mut local_value_results = Vec::new();
    let mut qualifiers = Vec::new();
    let mut constructed_structs = std::collections::BTreeSet::new();
    let mut expression_assignments = Vec::new();
    let mut aggregate_inputs = Vec::new();
    for ordinal in ordinals {
        let (tag, ty) = match operation(session, root, ordinal) {
            Ok((operation, ty, _)) => (operation, ty),
            // A caller cannot treat incomplete operation facts as a complete
            // ownership plan or as authorization for code generation.
            Err(cause) => return Err(cause),
        };
        let node = SemanticNode::Expression(ordinal);
        if let Some(transport) = inspect_value_transport(session, root, ordinal, tag, &ty)? {
            value_sources.push(transport);
        } else if (matches!(ty, SemanticType::Primitive(_))
            && !matches!(tag, SemanticOperation::InvokeName | SemanticOperation::InvokePlace))
            || (tag == SemanticOperation::ConstructArray
                && fixed_scalar_array(&ty))
        {
            // Non-place scalar results and finite constructions of only
            // scalar elements carry no existing allocation receipt. The
            // receiver's materialization stays separate. Do not generalize
            // this to a loaded, runtime-length, or generated array.
            local_value_results.push(ordinal);
        }
        if tag == SemanticOperation::ConstructStruct {
            constructed_structs.insert(ordinal);
            qualifiers.extend(field_qualifiers(session, root, node)?);
        }
        if matches!(tag, SemanticOperation::InvokeName | SemanticOperation::InvokePlace) {
            calls.push(prepare_call(session, root, ordinal)?);
        }
        if matches!(tag, SemanticOperation::ConstructStruct | SemanticOperation::ConstructEnum | SemanticOperation::ConstructArray) {
            let SemanticFact::Operands(operands) = read(session, SemanticQuery::Operands {
                root: root.clone(), parent: node,
            })? else { return Err(MissingPlaceFact::InvalidShape); };
            for operand in operands {
                if !matches!(operand.role, SemanticOperandRole::AggregateField(_) | SemanticOperandRole::AggregateElement(_)) {
                    continue;
                }
                let SemanticNode::Expression(producer) = operand.child else { return Err(MissingPlaceFact::InvalidShape); };
                aggregate_inputs.push(AggregateInput { producer, consumer: ordinal, member: operand.role });
            }
        }
        if let SemanticOperation::Assign(compound) = tag {
            let group = prepare_expression_assignment(session, root, ordinal, compound)?;
            for place in &group.destinations {
                places.push(AccessOccurrence { point: group.previous, place: place.clone(),
                    intent: if compound.is_some() { AccessIntent::Observe } else { AccessIntent::Snapshot },
                });
                places.push(AccessOccurrence { point: group.install, intent: AccessIntent::Write, place: place.clone() });
            }
            expression_assignments.push(group);
            continue;
        }
        let (point, role, intent) = match tag {
            SemanticOperation::CheckedAddress(mode) =>
                (SemanticFlowPoint::Execute(node), SemanticOperandRole::ExpressionPlace, AccessIntent::Borrow(mode)),
            SemanticOperation::RawAddress =>
                (SemanticFlowPoint::Execute(node), SemanticOperandRole::ExpressionPlace, AccessIntent::ExposeRawAddress),
            SemanticOperation::LoadPlace | SemanticOperation::LoadIndexedPlace =>
                (SemanticFlowPoint::Execute(node), SemanticOperandRole::ExpressionPlace, AccessIntent::Observe),
            SemanticOperation::InvokePlace =>
                (SemanticFlowPoint::SelectInvocation { occurrence: ordinal },
                 SemanticOperandRole::IndexedCallablePlace, AccessIntent::CallThroughPlace),
            _ => continue,
        };
        let SemanticNode::Place(place) = child(session, root, node, role)? else {
            return Err(MissingPlaceFact::InvalidShape);
        };
        places.push(AccessOccurrence { point, intent, place: prepare_place(session, root, place)? });
    }
    let groups = flow.edges.iter().flat_map(|edge| [edge.from, edge.to]).filter_map(|point| {
        match point {
            SemanticFlowPoint::PreviousValues(SemanticAssignmentSite::Block { block, item }) =>
                Some((block, item)),
            _ => None,
        }
    }).collect::<std::collections::BTreeSet<_>>();
    let block_assignments: Vec<_> = groups.iter().map(|&(block, item)| prepare_assignment(session, root, block, item))
        .collect::<Result<_, _>>()?;
    for group in &block_assignments {
        places.extend(group.destinations.iter().cloned().map(|place| AccessOccurrence {
            point: group.previous,
            intent: if group.evaluations.compound.is_some() { AccessIntent::Observe } else { AccessIntent::Snapshot },
            place,
        }));
        places.extend(group.destinations.iter().cloned().map(|place| AccessOccurrence {
            point: group.install, intent: AccessIntent::Write, place,
        }));
    }
    let binding_points = flow.edges.iter().flat_map(|edge| [edge.from, edge.to]).filter_map(|point| {
        match point {
            SemanticFlowPoint::Install { block, item } if !groups.contains(&(block, item)) =>
                Some((block, item)),
            _ => None,
        }
    }).collect::<std::collections::BTreeSet<_>>();
    let bindings = binding_points.into_iter().map(|(block, item)| {
        let fact = read(session, SemanticQuery::BindingInstall { root: root.clone(), block, item })?;
        let SemanticFact::BindingInstall(binding) = fact else {
            return Err(MissingPlaceFact::InvalidShape);
        };
        Ok((SemanticFlowPoint::Install { block, item }, binding))
    }).collect::<Result<Vec<_>, _>>()?;
    for (install, binding) in &bindings {
        for receiver in &binding.receivers {
            let Some(operand) = receiver.allocator else { continue; };
            qualifiers.push(AllocationQualifier {
                receiver: QualifiedReceiver::Binding {
                    install: *install, position: receiver.position, storage: receiver.storage.clone(),
                },
                allocator: allocator_at(session, root, operand, true)?,
            });
        }
    }
    let materializations = fallible_materializations(session, root, &flow, &bindings)?;
    let closures = closure_constructions_where(session, root, |point| runtime_points.contains(&point))?;
    let resource_intents: Vec<_> = calls.iter().filter_map(|call| {
        call.resource_intent().transpose().map(|intent| intent.map(|intent| (call.execution, intent)))
    }).collect::<Result<_, _>>()?;
    let mut region_releases = Vec::new();
    for &(point, intent) in &resource_intents {
        let ResourceIntent::ReleaseAll { allocator } = intent else { continue; };
        let selection = allocator_at(session, root, allocator, false)?;
        if selection.protocol.free_all.is_none() {
            return Err(MissingPlaceFact::InvalidShape);
        }
        // Protocol availability and instance provenance are separate:
        // two values of this same nominal type need not share a region.
        region_releases.push((point, selection));
    }
    Ok(PreparedAccesses { local_value_results,
        flow, places, calls, value_sources, resource_intents, region_releases, block_assignments, bindings,
        fallible_materializations: materializations, qualifiers, constructed_structs, expression_assignments, aggregate_inputs, closures,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scalar::{
        derive_scalar_declarations_from_cst, prepare_scalar_project, ScalarPreparationInputs,
        ScalarTargetLayout, SemanticBodyId,
    };
    use wosy_syntax::SourceIdentity;

    #[test]
    fn runtime_projection_leaves_disconnected_prepared_recipe_unexecuted() {
        use SemanticFlowPoint as P;
        use SemanticNode as N;
        use super::super::{SemanticFlowEdge, SemanticFlowGuard as Guard};
        let entry = P::Enter(N::Expression(0));
        let end = P::Leave(N::Expression(0));
        let runtime_left = P::Execute(N::Expression(1));
        let runtime_right = P::Execute(N::Expression(2));
        let recipe_enter = P::Enter(N::Expression(3));
        let recipe_effect = P::Execute(N::Expression(3));
        let left = SemanticFlowEdge { from: entry, to: runtime_left, guard: Guard::Boolean { condition: 0, value: true } };
        let right = SemanticFlowEdge { from: entry, to: runtime_right, guard: Guard::Boolean { condition: 0, value: false } };
        let done = SemanticFlowEdge { from: runtime_right, to: end, guard: Guard::Next };
        let disconnected = SemanticFlowEdge { from: recipe_enter, to: recipe_effect, guard: Guard::Next };
        let disconnected_join = SemanticFlowEdge { from: recipe_effect, to: end, guard: Guard::Next };
        let (runtime, points) = restrict_to_runtime_entry(SemanticFlow {
            entry, completion: end, edges: vec![disconnected, left, disconnected_join, right, done],
        });
        assert_eq!(runtime.edges, [left, right, done]);
        assert!(points.contains(&end) && !points.contains(&recipe_effect));
    }

    #[test]
    fn indexed_read_is_anchored_to_its_execution_point() {
        let source = SourceIdentity::new("project".into(), "pkg".into(), "main.w".into(), "r1".into());
        let parsed = crate::parse_source(source.clone(), r#"%%start
u8() inspect = fn {
    u8[2] data = [2,3];
    data[1]
};
%%end"#.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "inspect".into() };
        let SemanticLookup::Found(templates) = prepared.semantic_templates(&id).result else {
            panic!("missing inspect template");
        };
        let [template] = templates.as_slice() else { panic!("expected one inspect template"); };
        let root = SemanticExecutionAddress::Callable(template.id.clone());
        let mut query = prepared.semantic_queries();
        let accesses = place_accesses(&mut query, &root).expect("typed accesses");
        let [read] = accesses.places.as_slice() else {
            panic!("expected one indexed read: {:?}", accesses.places);
        };
        assert_eq!(read.intent, AccessIntent::Observe);
        assert!(accesses.calls.is_empty());
        assert!(accesses.flow.edges.iter().any(|edge| edge.to == read.point));
        assert!(query.finish().receipts().any(|receipt| matches!(receipt.query,
            SemanticQuery::Flow(_))));
    }

    #[test]
    fn prepare_path_for_ordered_typed_field_and_index() {
        let source = SourceIdentity::new("project".into(), "pkg".into(), "main.w".into(), "r1".into());
        let parsed = crate::parse_source(source.clone(), r#"%%start
struct Record { u8[2] bytes; }
unit() update = fn {
    Record record = { .bytes = [2,3]; };
    record.bytes[1] = 8;
};
%%end"#.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "update".into() };
        let SemanticLookup::Found(templates) = prepared.semantic_templates(&id).result else {
            panic!("missing update template");
        };
        let [template] = templates.as_slice() else { panic!("expected one update template"); };
        let ordinal = template.body.occurrences().find(|row| row.operation == SemanticOperation::IndexedPlace)
            .expect("missing indexed place").ordinal;
        let root = SemanticExecutionAddress::Callable(template.id.clone());
        let mut query = prepared.semantic_queries();
        let place = prepare_place(&mut query, &root, ordinal).expect("typed indexed field");
        assert!(matches!(place.root, PlaceRoot::Storage(SemanticStorageFact::Local(_))));
        assert!(matches!(place.steps.as_slice(), [
            PlaceStep::Field(SemanticProjection::Field { name, .. }),
            PlaceStep::Index { constant: Some(SemanticConstant::Integer(value)), .. },
        ] if name == "bytes" && value == &1.into()));
        let accesses = place_accesses(&mut query, &root).expect("typed block assignment");
        let [group] = accesses.block_assignments.as_slice() else { panic!("one assignment expected"); };
        assert_eq!(group.destinations, [place]);
        assert_eq!(group.evaluations.outputs.len(), 1);
        let [(_, binding)] = accesses.bindings.as_slice() else { panic!("one binding expected"); };
        assert_eq!(binding.receivers.len(), 1);
        assert!(matches!(binding.receivers[0].storage,
            SemanticStorageFact::Local(crate::scalar::SemanticLocalSlot::Item { .. })));
        assert!(accesses.flow.edges.iter().any(|edge| edge.from == group.previous && edge.to == group.install));
        let receipts = query.finish();
        assert!(receipts.receipts().any(|receipt| matches!(receipt.query, SemanticQuery::Projection { .. })));
        assert!(receipts.receipts().any(|receipt| matches!(receipt.query, SemanticQuery::AssignmentGroup { .. })));
        assert!(receipts.receipts().any(|receipt| matches!(receipt.query, SemanticQuery::BindingInstall { .. })));
    }
}
