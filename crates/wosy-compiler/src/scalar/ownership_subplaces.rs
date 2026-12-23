//! Projected reference transport. Expand only paths demanded by an actual
//! use, not every array element or every field of each aggregate version.

use super::ownership_flow::{LoweringError, OriginKey, TransferTarget, TransferUse};
use super::ownership_origins::Point;
use super::ownership_specialization::Context;
use super::ownership_prepare::{self, PlaceRoot, PlaceStep, PreparedAccesses, PreparedPlace, ValueSource};
use super::{SemanticConstant, SemanticExecutionAddress, SemanticFact, SemanticFlowPoint, SemanticLookup,
    SemanticInvocationTarget, SemanticLocalSlot, SemanticNode, SemanticNominalId, SemanticOperandRole, SemanticOperation, SemanticProjection,
    SemanticQuery, SemanticQuerySession, SemanticStorageFact, SemanticType};
use num_bigint::BigInt;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) enum PathRoot {
    Storage(SemanticStorageFact),
    Value { occurrence: usize, output: usize },
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum Segment {
    Field { owner: SemanticNominalId, name: String },
    Index(BigInt),
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct Path {
    root: PathRoot,
    segments: Vec<Segment>,
}

impl Path {
    fn value(occurrence: usize, output: usize) -> Self {
        Self { root: PathRoot::Value { occurrence, output }, segments: Vec::new() }
    }

    pub(super) fn selected_output(occurrence: usize, output: usize, suffix: &[Segment]) -> Self {
        let mut path = Self::value(occurrence, output);
        path.segments.extend_from_slice(suffix);
        path
    }

    pub(super) fn stored(storage: &SemanticStorageFact) -> Self {
        Self { root: PathRoot::Storage(storage.clone()), segments: Vec::new() }
    }

    pub(super) fn storage_root(&self) -> Option<&SemanticStorageFact> {
        match &self.root {
            PathRoot::Storage(storage) => Some(storage),
            PathRoot::Value { .. } => None,
        }
    }

    pub(super) fn suffix(&self) -> &[Segment] {
        &self.segments
    }

    pub(super) fn contains(&self, other: &Self) -> bool {
        self.root == other.root && other.segments.starts_with(&self.segments)
    }

    pub(super) fn overlaps(&self, other: &Self) -> bool {
        self.root == other.root && (self.segments.starts_with(&other.segments)
            || other.segments.starts_with(&self.segments))
    }

    /// Move a physical subplace only when the consumed place covers
    /// its complete storage path. Moving one field never moves its
    /// parent backing or a sibling.
    pub(super) fn relocated(&self, taken: &Self, mut receiving: Self) -> Option<Self> {
        if self.root != taken.root { return None; }
        let tail = self.segments.strip_prefix(taken.segments.as_slice())?;
        receiving.segments.extend_from_slice(tail);
        Some(receiving)
    }

    pub(super) fn origin(&self) -> OriginKey {
        if self.segments.is_empty() {
            match &self.root {
                PathRoot::Storage(storage) => OriginKey::Slot(storage.clone()),
                PathRoot::Value { occurrence, output } => OriginKey::Value { occurrence: *occurrence, output: *output },
            }
        } else {
            OriginKey::Subplace(self.clone())
        }
    }
}

fn segment(field: &SemanticProjection) -> Option<Segment> {
    match field {
        SemanticProjection::Field { owner, name, raw_receiver: false, .. } =>
            Some(Segment::Field { owner: owner.clone(), name: name.clone() }),
        _ => None,
    }
}

pub(super) fn place_path(place: &PreparedPlace) -> Option<Path> {
    let PlaceRoot::Storage(storage) = &place.root else { return None; };
    let mut path = Path::stored(storage);
    for step in &place.steps {
        path.segments.push(match step {
            PlaceStep::Field(field) => segment(field)?,
            PlaceStep::Index { constant: Some(SemanticConstant::Integer(index)), .. } =>
                Segment::Index(index.clone()),
            _ => return None,
        });
    }
    Some(path)
}

fn source_path(source: &ValueSource) -> Option<Path> {
    match source {
        ValueSource::Named(PlaceRoot::Storage(storage)) => Some(Path::stored(storage)),
        ValueSource::Place(place) => place_path(place),
        ValueSource::Projection { receiver: SemanticNode::Expression(ordinal), projection } => {
            let mut path = Path::value(*ordinal, 0);
            path.segments.push(segment(projection)?);
            Some(path)
        }
        _ => None,
    }
}

#[derive(Clone, Copy)]
pub(super) enum Timing {
    Point(SemanticFlowPoint),
    Edge(usize),
}

struct Rule {
    at: Timing,
    target: Path,
    source: Path,
}

type Rules = HashMap<PathRoot, Vec<Rule>>;

fn observe(rule: Rule, rules: &mut Rules) {
    rules.entry(rule.target.root.clone()).or_default().push(rule);
}

/// An actual invocation is the producer for this demanded output leaf.
/// This is a dependency, not a proof that the call returns a local loan.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ProjectedOutput {
    pub(super) invocation: usize,
    pub(super) output: usize,
    pub(super) suffix: Vec<Segment>,
    pub(super) origin: OriginKey,
}

/// Entry definition for a parameter leaf. A later assignment to that
/// parameter remains a separate definition, dominated by its own point.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ProjectedInput {
    pub(super) position: usize,
    pub(super) suffix: Vec<Segment>,
    pub(super) ty: Option<SemanticType>,
    pub(super) origin: OriginKey,
}

#[derive(Default)]
pub(super) struct DescriptorSubplaces {
    pub(super) reads: BTreeMap<usize, OriginKey>,
    pub(super) invocations: BTreeMap<usize, OriginKey>,
    pub(super) transfers: Vec<(Timing, OriginKey, OriginKey)>,
    pub(super) unresolved: Vec<OriginKey>,
}

/// Typed demand that cannot be reduced to a constant index. Keep its
/// original evaluator and prepared path available for the point-sensitive
/// refinement instead of confusing it with an absent reference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct DynamicDemand {
    pub(super) at: SemanticFlowPoint,
    pub(super) occurrence: usize,
    pub(super) place: PreparedPlace,
    pub(super) indices: Vec<SemanticNode>,
}

/// An unresolved indexed write can alter earlier apparent origins
/// of static projections. Its absence from the exact transport rows
/// must not make a later observation look closed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct DynamicWrite {
    pub(super) at: SemanticFlowPoint,
    pub(super) place: PreparedPlace,
    pub(super) indices: Vec<SemanticNode>,
}

fn dynamic_indices(place: &PreparedPlace) -> Vec<SemanticNode> {
    place.steps.iter().filter_map(|step| match step {
        PlaceStep::Index { operand, constant: None, .. } => Some(*operand),
        _ => None,
    }).collect()
}

pub(super) struct SubplacePlan {
    pub(super) reads: BTreeMap<usize, OriginKey>,
    pub(super) transfers: Vec<(Timing, OriginKey, OriginKey)>,
    pub(super) missing: Vec<OriginKey>,
    pub(super) call_outputs: Vec<ProjectedOutput>,
    pub(super) formal_inputs: Vec<ProjectedInput>,
    pub(super) descriptors: DescriptorSubplaces,
    pub(super) dynamic_references: Vec<DynamicDemand>,
    pub(super) dynamic_writes: Vec<DynamicWrite>,
}

/// A neutral prepared edge forwards one returned value into an enclosing
/// expression. Both checked-reference and callable origin clients use
/// the same actual predecessor and producer, including output projection.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ValueJoin {
    pub(super) edge: usize,
    pub(super) occurrence: usize,
    pub(super) output: usize,
    pub(super) producer: usize,
    pub(super) projection: usize,
}

pub(super) fn collect_value_joins(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    accesses: &PreparedAccesses,
    points: &[SemanticFlowPoint],
) -> Result<Vec<ValueJoin>, LoweringError> {
    let mut result = Vec::new();
    let mut joins = HashMap::<_, Vec<_>>::new();
    for (edge, step) in accesses.flow.edges.iter().enumerate() {
        joins.entry((step.from, step.to)).or_default().push(edge);
    }
    for &point in points {
        let SemanticFlowPoint::Execute(node @ SemanticNode::Expression(occurrence)) = point else { continue; };
        let (tag, _, _) = ownership_prepare::operation(session, root, occurrence)?;
        if !matches!(tag, SemanticOperation::SelectValue | SemanticOperation::Match | SemanticOperation::Block) {
            continue;
        }
        let SemanticFact::Operands(operands) = ownership_prepare::read(session,
            SemanticQuery::Operands { root: root.clone(), parent: node },
        )? else { return Err(LoweringError::InvalidPoint); };
        for operand in operands {
            if !matches!(operand.role, SemanticOperandRole::ThenBranch | SemanticOperandRole::ElseBranch
                | SemanticOperandRole::BlockBody | SemanticOperandRole::MatchArm(_))
            {
                continue;
            }
            let child @ SemanticNode::Block(block) = operand.child else { return Err(LoweringError::InvalidPoint); };
            let Some(edges) = joins.get(&(SemanticFlowPoint::Leave(child), point)) else { continue; };
            let SemanticFact::PublishedOutputs(outputs) = ownership_prepare::read(session,
                SemanticQuery::PublishedOutputs { root: root.clone(), block },
            )? else { return Err(LoweringError::InvalidPoint); };
            for output in outputs {
                let SemanticNode::Expression(producer) = output.producer else {
                    return Err(LoweringError::InvalidPoint);
                };
                for &edge in edges {
                    result.push(ValueJoin { edge, occurrence, output: output.position,
                        producer, projection: output.projection });
                }
            }
        }
    }

    Ok(result)
}

fn literal_member_segment(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    transport: &TransferUse,
    occurrence: usize,
    member: SemanticOperandRole,
) -> Result<Option<Segment>, LoweringError> {
    Ok(match member {
        SemanticOperandRole::AggregateField(_) => {
            match session.read(SemanticQuery::LiteralField { root: root.clone(), ordinal: transport.producer }) {
                SemanticLookup::Found(SemanticFact::Projection(field)) => segment(&field),
                _ => None,
            }
        }
        SemanticOperandRole::AggregateElement(index) => {
            let (tag, _, _) = ownership_prepare::operation(session, root, occurrence)?;
            (tag == SemanticOperation::ConstructArray).then(|| Segment::Index(BigInt::from(index)))
        }
        _ => None,
    })
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct FieldValue {
    pub(super) occurrence: usize,
    pub(super) output: usize,
    pub(super) suffix: Vec<Segment>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum FieldDestination {
    Installed(Path),
    Returned(usize),
    Argument { selected: Point, position: usize },
    Discarded,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct QualifiedFieldTransfer {
    pub(super) input: FieldValue,
    pub(super) commit: Point,
    pub(super) destination: FieldDestination,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct QualifiedFieldLink {
    pub(super) input: FieldValue,
    pub(super) output: FieldValue,
    /// A branch join lives on its actual incoming edge.
    pub(super) edge: Option<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct QualifiedFieldRoute {
    pub(super) qualification: usize,
    pub(super) links: Vec<QualifiedFieldLink>,
    pub(super) destinations: Vec<QualifiedFieldTransfer>,
    pub(super) open: bool,
}

/// Follow only authored qualifiers. These are candidate destinations of
/// a value, not claims that all transports move a physical allocation.
pub(super) fn route_qualified_fields(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    accesses: &PreparedAccesses,
    transports: &[TransferUse],
    joins: &[ValueJoin],
    points: &[SemanticFlowPoint],
    completion: Point,
) -> Result<Vec<QualifiedFieldRoute>, LoweringError> {
    use ownership_prepare::QualifiedReceiver;
    let fields = accesses.qualifiers.iter().filter_map(|qualifier| match &qualifier.receiver {
        QualifiedReceiver::Field { construction, field } => Some((*construction, segment(field))),
        _ => None,
    }).collect::<Vec<_>>();
    if fields.is_empty() { return Ok(Vec::new()); }
    let mut consumers = HashMap::<_, Vec<_>>::new();
    for transport in transports {
        consumers.entry((transport.producer, transport.projection)).or_default().push(transport);
    }
    let mut join_links = HashMap::<_, Vec<_>>::new();
    for join in joins {
        let from = accesses.flow.edges.get(join.edge).ok_or(LoweringError::InvalidPoint)?.from;
        join_links.entry((join.producer, join.projection)).or_default().push((join, from));
    }
    let mut result = Vec::with_capacity(fields.len());
    for (qualification, (construction, field)) in fields.into_iter().enumerate() {
        let mut route = QualifiedFieldRoute { qualification, links: Vec::new(), destinations: Vec::new(), open: false };
        let (SemanticFlowPoint::Execute(SemanticNode::Expression(occurrence)), Some(field)) = (construction, field) else {
            route.open = true;
            result.push(route);
            continue;
        };
        let mut pending = VecDeque::from([FieldValue { occurrence, output: 0, suffix: vec![field] }]);
        let mut seen = std::collections::BTreeSet::new();
        while let Some(value) = pending.pop_front() {
            if !seen.insert(value.clone()) { continue; }
            let key = (value.occurrence, value.output);
            let linked = join_links.get(&key).map(Vec::as_slice).unwrap_or_default();
            for &(join, _) in linked {
                let next = FieldValue { occurrence: join.occurrence, output: join.output, suffix: value.suffix.clone() };
                route.links.push(QualifiedFieldLink { input: value.clone(), output: next.clone(), edge: Some(join.edge) });
                pending.push_back(next);
            }
            let mut handled = !linked.is_empty();
            for transport in consumers.get(&key).into_iter().flatten() {
                handled = true;
                let destination = match &transport.target {
                    TransferTarget::Binding(storage) => {
                        let mut path = Path::stored(storage);
                        path.segments.extend_from_slice(&value.suffix);
                        FieldDestination::Installed(path)
                    }
                    TransferTarget::Assignment { destination, .. } => {
                        let Some(mut path) = place_path(destination) else { route.open = true; continue; };
                        path.segments.extend_from_slice(&value.suffix);
                        FieldDestination::Installed(path)
                    }
                    TransferTarget::Aggregate { occurrence, member } => {
                        let Some(prefix) = literal_member_segment(session, root, transport, *occurrence, *member)?
                            else { route.open = true; continue; };
                        let suffix = std::iter::once(prefix).chain(value.suffix.iter().cloned()).collect();
                        let next = FieldValue { occurrence: *occurrence, output: 0, suffix };
                        route.links.push(QualifiedFieldLink { input: value.clone(), output: next.clone(), edge: None });
                        pending.push_back(next);
                        continue;
                    }
                    TransferTarget::Published { output, .. } if transport.commit == completion =>
                        FieldDestination::Returned(*output),
                    TransferTarget::Published { .. } => {
                        let point = points.get(transport.commit.0).ok_or(LoweringError::InvalidPoint)?;
                        if !linked.iter().any(|(_, from)| from == point) { route.open = true; }
                        continue;
                    }
                    TransferTarget::Argument { selection, position } =>
                        FieldDestination::Argument { selected: *selection, position: *position },
                    TransferTarget::DiscardedOutput { .. } => FieldDestination::Discarded,
                };
                route.destinations.push(QualifiedFieldTransfer { input: value.clone(), commit: transport.commit, destination });
            }
            if !handled { route.open = true; }
        }
        result.push(route);
    }
    Ok(result)
}

/// Discover only the demanded formal leaf's type. The current template
/// supplies its concrete root; each segment comes from a prepared
/// nominal definition or array element type. A leaf type is not an
/// index-validity proof and never supplies a lifeline for an open path.
fn projected_formal_type(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    context: &Context,
    position: usize,
    suffix: &[Segment],
) -> Option<SemanticType> {
    let SemanticExecutionAddress::Callable(template) = root else { return None; };
    let SemanticType::Callable { parameters, .. } = &template.signature else { return None; };
    let mut ty = parameters.get(position)?.clone();
    context.instantiate(&mut ty).ok()?;
    projected_checked_type(session, context, ty, suffix)
}

/// The selected signature has already been instantiated. Walk the same
/// Prepare declarations for input and result leaves, recording nominal
/// reads in this body's session. No alias or backing is inferred here.
pub(super) fn projected_checked_type(
    session: &mut SemanticQuerySession<'_>,
    context: &Context,
    mut ty: SemanticType,
    suffix: &[Segment],
) -> Option<SemanticType> {
    for segment in suffix {
        ty = match (segment, ty) {
            (Segment::Field { owner, name }, SemanticType::Struct { module, name: nominal })
                if module == owner.module && nominal == owner.name => {
                let SemanticLookup::Found(SemanticFact::Definition(super::SemanticDefinition::Struct { fields, .. })) =
                    session.read(SemanticQuery::NominalDefinition(owner.clone())) else { return None; };
                fields.into_iter().find(|field| field.name == *name)?.ty
            }
            (Segment::Index(_), SemanticType::Array { element, .. } | SemanticType::RuntimeArray { element }) => *element,
            _ => return None,
        };
        context.instantiate(&mut ty).ok()?;
    }
    matches!(ty, SemanticType::CheckedReference { .. }).then_some(ty)
}

pub(super) fn plan(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    accesses: &PreparedAccesses,
    transports: &[TransferUse],
    context: &Context,
    points: &[SemanticFlowPoint],
    joins: &[ValueJoin],
    coordinates: &HashMap<SemanticFlowPoint, Point>,
    external_demand: impl IntoIterator<Item = Path>,
) -> Result<SubplacePlan, LoweringError> {
    let mut plan = SubplacePlan { reads: BTreeMap::new(), transfers: Vec::new(), missing: Vec::new(), call_outputs: Vec::new(), formal_inputs: Vec::new(), descriptors: DescriptorSubplaces::default(), dynamic_references: Vec::new(), dynamic_writes: Vec::new() };
    let mut demand = external_demand.into_iter().collect::<VecDeque<_>>();
    let mut descriptor_demand = VecDeque::new();
    let mut rules = Rules::new();
    for value in &accesses.value_sources {
        let mut ty = value.ty.clone();
        context.instantiate(&mut ty)?;
        let Some(source) = source_path(&value.source) else {
            if let ValueSource::Place(place) = &value.source {
                if matches!(ty, SemanticType::CheckedReference { .. }) {
                    let indices = dynamic_indices(place);
                    if !indices.is_empty() {
                        plan.dynamic_references.push(DynamicDemand {
                            at: value.point, occurrence: value.occurrence,
                            place: place.clone(), indices,
                        });
                    }
                }
            }
            continue;
        };
        if !source.segments.is_empty() && matches!(ty, SemanticType::CheckedReference { .. }) {
            plan.reads.insert(value.occurrence, source.origin());
            demand.push_back(source.clone());
        }
        if !source.segments.is_empty() && matches!(ty, SemanticType::Callable { .. }) {
            plan.descriptors.reads.insert(value.occurrence, source.origin());
            descriptor_demand.push_back(source.clone());
        }
        observe(Rule { at: Timing::Point(value.point), target: Path::value(value.occurrence, 0), source }, &mut rules);
    }
    for group in &accesses.expression_assignments {
        for place in &group.destinations {
            let mut ty = place.ty.clone();
            context.instantiate(&mut ty)?;
            if !place.steps.is_empty() && matches!(ty, SemanticType::CheckedReference { .. }) {
                demand.extend(place_path(place));
            }
        }
    }
    for (index, call) in accesses.calls.iter().enumerate() {
        let path = match &call.call.target {
            SemanticInvocationTarget::Field { receiver, field } => segment(field).map(|field| {
                let mut path = Path::stored(receiver);
                path.segments.push(field);
                path
            }),
            SemanticInvocationTarget::Indirect => accesses.places.iter().find(|row|
                row.point == call.selection && row.intent == ownership_prepare::AccessIntent::CallThroughPlace
            ).and_then(|row| place_path(&row.place)).filter(|path| !path.segments.is_empty()),
            _ => None,
        };
        if let Some(path) = path {
            plan.descriptors.invocations.insert(index, path.origin());
            descriptor_demand.push_back(path);
        }
    }
    plan.dynamic_writes = accesses.places.iter().filter_map(|access| {
        if access.intent != ownership_prepare::AccessIntent::Write { return None; }
        let indices = dynamic_indices(&access.place);
        (!indices.is_empty()).then(|| DynamicWrite { at: access.point, place: access.place.clone(), indices })
    }).collect();
    if demand.is_empty() && descriptor_demand.is_empty() {
        return Ok(plan);
    }

    for transport in transports {
        let Some(at) = points.get(transport.commit.0).copied() else {
            return Err(LoweringError::InvalidPoint);
        };
        let source = Path::value(transport.producer, transport.projection);
        let target = match &transport.target {
            TransferTarget::Binding(storage) => Some(Path::stored(storage)),
            TransferTarget::Assignment { destination, .. } => place_path(destination),
            TransferTarget::Aggregate { occurrence, member } => {
                let mut target = Path::value(*occurrence, 0);
                let selected = literal_member_segment(session, root, transport, *occurrence, *member)?;
                selected.map(|selected| { target.segments.push(selected); target })
            }
            _ => None,
        };
        if let Some(target) = target {
            observe(Rule { at: Timing::Point(at), target, source }, &mut rules);
        }
    }
    for group in &accesses.expression_assignments {
        if !coordinates.contains_key(&group.previous) {
            return Err(LoweringError::InvalidPoint);
        }
        for (output, destination) in group.destinations.iter().enumerate() {
            if let Some(source) = place_path(destination) {
                observe(Rule { at: Timing::Point(group.previous), target: Path::value(group.occurrence, output), source }, &mut rules);
            }
        }
    }

    for row in joins {
        observe(Rule { at: Timing::Edge(row.edge), target: Path::value(row.occurrence, row.output),
            source: Path::value(row.producer, row.projection) }, &mut rules);
    }

    let mut seen_descriptors = HashSet::new();
    while let Some(target) = descriptor_demand.pop_front() {
        if target.segments.is_empty() || !seen_descriptors.insert(target.clone()) { continue; }
        let mut defined = false;
        for rule in rules.get(&target.root).into_iter().flatten() {
            let Some(suffix) = target.segments.strip_prefix(rule.target.segments.as_slice()) else { continue; };
            let mut source = rule.source.clone();
            source.segments.extend_from_slice(suffix);
            defined = true;
            plan.descriptors.transfers.push((rule.at, target.origin(), source.origin()));
            descriptor_demand.push_back(source);
        }
        let has_inbound_value = matches!(target.root,
            PathRoot::Storage(SemanticStorageFact::Local(SemanticLocalSlot::Parameter { .. })
                | SemanticStorageFact::Module(_) | SemanticStorageFact::Capture { .. }));
        if !defined || has_inbound_value {
            plan.descriptors.unresolved.push(target.origin());
        }
    }

    let calls = accesses.calls.iter().enumerate().filter_map(|(index, call)| {
        let SemanticFlowPoint::Execute(SemanticNode::Expression(occurrence)) = call.execution else {
            return None;
        };
        Some((occurrence, (index, call.call.signature.outputs.len())))
    }).collect::<HashMap<_, _>>();
    let mut seen = HashSet::new();
    while let Some(target) = demand.pop_front() {
        if target.segments.is_empty() || !seen.insert(target.clone()) {
            continue;
        }
        let mut defined = false;
        if let PathRoot::Storage(SemanticStorageFact::Local(SemanticLocalSlot::Parameter { position })) = &target.root {
            plan.formal_inputs.push(ProjectedInput {
                position: *position,
                suffix: target.segments.clone(),
                ty: projected_formal_type(session, root, context, *position, &target.segments),
                origin: target.origin(),
            });
            defined = true;
        }
        for rule in rules.get(&target.root).into_iter().flatten() {
            let Some(suffix) = target.segments.strip_prefix(rule.target.segments.as_slice()) else { continue; };
            let mut source = rule.source.clone();
            source.segments.extend_from_slice(suffix);
            defined = true;
            plan.transfers.push((rule.at, target.origin(), source.origin()));
            demand.push_back(source);
        }
        if !defined {
            if let PathRoot::Value { occurrence, output } = &target.root {
                if let Some(&(invocation, arity)) = calls.get(occurrence) {
                    if *output >= arity {
                        return Err(LoweringError::InvalidPoint);
                    }
                    plan.call_outputs.push(ProjectedOutput {
                        invocation,
                        output: *output,
                        suffix: target.segments.clone(),
                        origin: target.origin(),
                    });
                    continue;
                }
            }
            plan.missing.push(target.origin());
        }
    }
    Ok(plan)
}
