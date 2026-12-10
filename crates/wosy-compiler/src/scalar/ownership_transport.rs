//! Transfer channels and logical availability, using prepared execution
//! order and policy facts rather than the backend's memory representation.

use super::ownership_flow::{LocalOriginFacts, LoweringError};
use super::ownership_origins::{Origins, Point};
use super::ownership_prepare::{self, AccessIntent, IndexComparison, IndexRelation, PlaceRelation, PlaceRoot,
    PlaceStep, PreparedPlace, ValueSource, ValueTransport};
use super::{CopyPolicy, SemanticAssignmentSite, SemanticBindingStep, SemanticBindingValue, SemanticExecutionAddress, SemanticFact,
    SemanticFlowPoint, SemanticNode, SemanticOperandRole, SemanticQuery, SemanticQuerySession,
    SemanticStorageFact};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum TransferTarget {
    Binding(SemanticStorageFact),
    Assignment { previous: Point, destination: PreparedPlace },
    Argument { selection: Point, position: usize },
    Aggregate { occurrence: usize, member: SemanticOperandRole },
    DiscardedOutput { occurrence: usize },
    Published { block: usize, output: usize },
}

/// One actual consumption channel of an ordered value snapshot. Policy and
/// actual storage remain on the producer; completing the move validates the
/// reached owner rather than assuming this target receives an allocation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct TransferUse {
    pub(super) producer: usize,
    pub(super) projection: usize,
    pub(super) commit: Point,
    pub(super) target: TransferTarget,
}

pub(super) fn binding_value(
    initialization: &SemanticBindingStep,
    position: usize,
) -> Result<Option<(usize, usize)>, LoweringError> {
    let SemanticBindingStep::Values { primary, secondary } = initialization else { return Ok(None); };
    let value = match position {
        0 => (*primary, 0),
        index => match secondary.get(index - 1) {
            Some(SemanticBindingValue::Project { output }) => (*primary, *output),
            Some(SemanticBindingValue::Evaluate { position, occurrence }) if *position == index =>
                (*occurrence, 0),
            _ => return Err(LoweringError::InvalidPoint),
        },
    };
    Ok(Some(value))
}

pub(super) fn transfer_uses(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
    access: &ownership_prepare::PreparedAccesses,
    points: &HashMap<SemanticFlowPoint, Point>,
) -> Result<Vec<TransferUse>, LoweringError> {
    let point = |key| points.get(&key).copied().ok_or(LoweringError::InvalidPoint);
    let mut output_sources = HashMap::with_capacity(access.calls.len() + access.expression_assignments.len());
    for call in &access.calls {
        if let SemanticFlowPoint::Execute(SemanticNode::Expression(producer)) = call.execution {
            if output_sources.insert(producer, call.call.signature.outputs.len()).is_some() { return Err(LoweringError::InvalidPoint); }
        }
    }
    for assignment in &access.expression_assignments {
        // This expression produces previous values, one for each typed
        // destination, regardless of how many RHS lanes it consumed.
        if output_sources.insert(assignment.occurrence, assignment.destinations.len()).is_some() {
            return Err(LoweringError::InvalidPoint);
        }
    }
    let mut records = Vec::new();
    for (install, binding) in &access.bindings {
        let SemanticBindingStep::Values { primary, secondary } = &binding.initialization else { continue; };
        let mut used = HashSet::new();
        let commit = point(*install)?;
        for receiver in &binding.receivers {
            if let Some((producer, projection)) = binding_value(&binding.initialization, receiver.position)? {
                if !used.insert((producer, projection)) { return Err(LoweringError::InvalidPoint); }
                records.push(TransferUse { producer, projection, commit,
                    target: TransferTarget::Binding(receiver.storage.clone()) });
            }
        }
        // Each source is evaluated once. Additional outputs of that
        // selected call are not another initializer or another owner
        // of the same binding, even when some lanes are retained.
        for producer in std::iter::once(*primary).chain(secondary.iter().filter_map(|row| match row {
            SemanticBindingValue::Evaluate { occurrence, .. } => Some(*occurrence),
            SemanticBindingValue::Project { .. } => None,
        })) {
            let Some(&output_count) = output_sources.get(&producer) else { continue; };
            for projection in 0..output_count {
                if !used.contains(&(producer, projection)) {
                    records.push(TransferUse { producer, projection, commit,
                        target: TransferTarget::DiscardedOutput { occurrence: producer } });
                }
            }
        }
    }
    for group in &access.block_assignments {
        if group.destinations.len() != group.evaluations.outputs.len() {
            return Err(LoweringError::InvalidPoint);
        }
        let previous = point(group.previous)?;
        let commit = point(group.install)?;
        if group.evaluations.compound.is_none() {
            for (destination, &(producer, projection)) in group.destinations.iter().zip(&group.evaluations.outputs) {
                records.push(TransferUse { producer, projection, commit,
                    target: TransferTarget::Assignment { previous, destination: destination.clone() } });
            }
        }
        for &(producer, projection) in &group.evaluations.discarded_outputs {
            records.push(TransferUse { producer, projection, commit,
                target: TransferTarget::DiscardedOutput { occurrence: producer } });
        }
    }
    for group in &access.expression_assignments {
        let previous = point(group.previous)?;
        let commit = point(group.install)?;
        if group.compound.is_none() {
            for (destination, &(producer, projection)) in group.destinations.iter().zip(&group.replacements) {
                records.push(TransferUse { producer, projection, commit,
                    target: TransferTarget::Assignment { previous, destination: destination.clone() } });
            }
        }
        for &(producer, projection) in &group.discarded {
            records.push(TransferUse { producer, projection, commit,
                target: TransferTarget::DiscardedOutput { occurrence: group.occurrence } });
        }
    }
    let discard_single_receiver_surplus = |producer, records: &mut Vec<TransferUse>| -> Result<(), LoweringError> {
        let Some(&output_count) = output_sources.get(&producer) else { return Ok(()); };
        let discarded_at = point(SemanticFlowPoint::Leave(SemanticNode::Expression(producer)))?;
        for projection in 1..output_count {
            records.push(TransferUse { producer, projection, commit: discarded_at,
                target: TransferTarget::DiscardedOutput { occurrence: producer } });
        }
        Ok(())
    };
    for row in &access.aggregate_inputs {
        let commit = point(SemanticFlowPoint::Execute(SemanticNode::Expression(row.consumer)))?;
        records.push(TransferUse { producer: row.producer, projection: 0, commit,
            target: TransferTarget::Aggregate { occurrence: row.consumer, member: row.member },
        });
        discard_single_receiver_surplus(row.producer, &mut records)?;
    }
    for call in &access.calls {
        let selection = point(call.selection)?;
        let commit = point(call.execution)?;
        for (position, value) in &call.arguments {
            let SemanticNode::Expression(producer) = value else { return Err(LoweringError::InvalidPoint); };
            records.push(TransferUse { producer: *producer, projection: 0, commit,
                target: TransferTarget::Argument { selection, position: *position } });
            discard_single_receiver_surplus(*producer, &mut records)?;
        }
    }
    let blocks = std::iter::once(access.flow.entry)
        .chain(access.flow.edges.iter().flat_map(|edge| [edge.from, edge.to])).filter_map(|event| match event {
        SemanticFlowPoint::Leave(SemanticNode::Block(block)) => Some(block),
        _ => None,
    }).collect::<BTreeSet<_>>();
    for block in blocks {
        let commit = point(SemanticFlowPoint::Leave(SemanticNode::Block(block)))?;
        let SemanticFact::PublishedOutputs(outputs) = ownership_prepare::read(session,
            SemanticQuery::PublishedOutputs { root: root.clone(), block },
        )? else { return Err(LoweringError::InvalidPoint); };
        if !output_sources.is_empty() {
            // A discarded producer can be a statement rather than a
            // replacement RHS. The authored item and exact selected
            // final outputs, not expression spelling, determine that.
            let published = outputs.iter().map(|row| (row.producer, row.projection)).collect::<HashSet<_>>();
            let SemanticFact::Operands(operands) = ownership_prepare::read(session, SemanticQuery::Operands {
                root: root.clone(), parent: SemanticNode::Block(block),
            })? else { return Err(LoweringError::InvalidPoint); };
            let mut seen = HashSet::new();
            for operand in operands {
                if !matches!(operand.role, SemanticOperandRole::ExpressionItem { .. } | SemanticOperandRole::FinalOutput { .. }) {
                    continue;
                }
                let SemanticNode::Expression(producer) = operand.child else { continue; };
                if !seen.insert(producer) { continue; }
                let Some(&output_count) = output_sources.get(&producer) else { continue; };
                let commit = point(SemanticFlowPoint::Leave(operand.child))?;
                for projection in 0..output_count {
                    if !published.contains(&(operand.child, projection)) {
                        records.push(TransferUse { producer, projection, commit,
                            target: TransferTarget::DiscardedOutput { occurrence: producer } });
                    }
                }
            }
        }
        for row in outputs {
            let SemanticNode::Expression(producer) = row.producer else { return Err(LoweringError::InvalidPoint); };
            records.push(TransferUse { producer, projection: row.projection, commit,
                target: TransferTarget::Published { block, output: row.position } });
        }
    }
    Ok(records)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct MoveCandidate {
    pub(super) place: PreparedPlace,
    pub(super) at: Point,
    pub(super) destinations: BTreeSet<usize>,
}

/// Return possible moves of existing storage and the unresolved consuming
/// operations separately. No consumption is inferred for an arbitrary read,
/// a taking-address instruction, or a value with an uninstantiated policy.
fn value_place(
    value: &ValueTransport,
    root: &SemanticExecutionAddress,
    rows: &HashMap<usize, &ValueTransport>,
) -> Option<PreparedPlace> {
    let mut source = value;
    let mut fields = Vec::new();
    let mut seen = HashSet::new();
    let (base, mut steps) = loop {
        if !seen.insert(source.occurrence) {
            return None;
        }
        match &source.source {
            ValueSource::Named(base) => break (base.clone(), Vec::new()),
            ValueSource::Place(place) => break (place.root.clone(), place.steps.clone()),
            ValueSource::Projection { receiver: SemanticNode::Expression(base), projection } => {
                if !matches!(projection, super::SemanticProjection::Field { raw_receiver: false, .. }) {
                    return None;
                }
                fields.push(PlaceStep::Field(projection.clone()));
                source = rows.get(base)?;
            }
            _ => return None,
        }
    };
    steps.extend(fields.into_iter().rev());
    Some(PreparedPlace { owner: root.clone(), root: base, steps, ty: value.ty.clone() })
}

pub(super) fn move_candidates(
    facts: &LocalOriginFacts,
) -> (Vec<MoveCandidate>, Vec<usize>) {
    let rows = facts.value_sources.iter().map(|row| (row.occurrence, row)).collect::<HashMap<_, _>>();
    let typed_outputs = facts.calls.iter().filter_map(|row| {
        let SemanticFlowPoint::Execute(SemanticNode::Expression(producer)) = row.invocation.execution else { return None; };
        Some((producer, &row.invocation.call.signature.outputs))
    }).collect::<HashMap<_, _>>();
    let mut ledger = BTreeMap::<usize, MoveCandidate>::new();
    let mut unresolved = Vec::new();
    for (index, transfer) in facts.transfers.iter().enumerate() {
        let Some(value) = rows.get(&transfer.producer).filter(|_| transfer.projection == 0) else {
            // An exact ordinary scalar lane cannot carry a backing or
            // a closure descriptor. This does not extend to pointers
            // (even copyable references), which may carry a separate
            // allocation obligation along the return boundary.
            let prepared_scalar = transfer.projection == 0
                && facts.scalar_results.binary_search(&transfer.producer).is_ok();
            let call_scalar = matches!(typed_outputs.get(&transfer.producer).and_then(|rows| rows.get(transfer.projection)),
                Some(super::SemanticType::Primitive(_)));
            if !prepared_scalar && !call_scalar {
                unresolved.push(index);
            }
            continue;
        };
        match value.policy {
            CopyPolicy::Copy => {}
            CopyPolicy::Deferred => unresolved.push(index),
            CopyPolicy::Move => {
                if let Some(current) = ledger.get_mut(&value.occurrence) {
                    current.destinations.insert(index);
                } else if let Some(place) = value_place(value, &facts.root, &rows) {
                    ledger.insert(value.occurrence, MoveCandidate { place,
                        at: facts.points[&value.point], destinations: BTreeSet::from([index]) });
                } else {
                    unresolved.push(index);
                }
            }
        }
    }
    (ledger.into_values().collect(), unresolved)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct PossibleMovedUse {
    pub(super) moved: usize,
    pub(super) observation: Point,
    pub(super) access: PreparedPlace,
    pub(super) overlap: PlaceRelation,
}

/// A consumed previous-value output of an expression assignment.
/// Its ownership is taken at the frozen snapshot, not at the RHS,
/// and installation into the consumer has its own prepared boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct OldValueBackingMove {
    pub(super) from: super::ownership_subplaces::Path,
    pub(super) into: super::ownership_subplaces::Path,
    pub(super) previous: Point,
    pub(super) overwritten: Point,
    pub(super) installed: Point,
}

pub(super) fn retained_owner_snapshots(
    session: &mut SemanticQuerySession<'_>,
    access: &ownership_prepare::PreparedAccesses,
    transfers: &[TransferUse],
    points: &HashMap<SemanticFlowPoint, Point>,
) -> Vec<OldValueBackingMove> {
    use super::ownership_subplaces::{place_path, Path};
    if access.expression_assignments.is_empty() { return Vec::new(); }
    let mut consumers = HashMap::<_, Option<&TransferUse>>::new();
    for transfer in transfers {
        consumers.entry((transfer.producer, transfer.projection))
            .and_modify(|old| *old = None).or_insert(Some(transfer));
    }
    let mut rows = Vec::new();
    for group in &access.expression_assignments {
        if group.compound.is_some() { continue; }
        let Some(sources) = group.destinations.iter().map(place_path).collect::<Option<Vec<_>>>()
            else { continue; };
        if sources.iter().enumerate().any(|(index, path)|
            sources[..index].iter().any(|other| path.overlaps(other)))
        {
            continue;
        }
        for (position, (place, from)) in group.destinations.iter().zip(sources).enumerate() {
            let Some(Some(use_site)) = consumers.get(&(group.occurrence, position)) else { continue; };
            let TransferTarget::Binding(receiver) = &use_site.target else { continue; };
            if super::ownership_specialization::concrete_policy(session, &place.ty).ok() != Some(CopyPolicy::Move) {
                continue;
            }
            let (Some(&previous), Some(&overwritten)) = (points.get(&group.previous), points.get(&group.install))
                else { continue; };
            rows.push(OldValueBackingMove { from, into: Path::stored(receiver), previous,
                overwritten, installed: use_site.commit });
        }
    }
    rows
}

/// A move-only previous value that the receiver actually discarded.
/// Its snapshot, overwrite and discard are distinct semantically; a
/// later physical-placement proof must select which backing it owned.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct OldValueDiscard {
    pub(super) source: super::ownership_subplaces::Path,
    pub(super) previous: Point,
    pub(super) overwritten: Point,
    pub(super) discarded: Point,
}

pub(super) fn discarded_owner_snapshots(
    session: &mut SemanticQuerySession<'_>,
    access: &ownership_prepare::PreparedAccesses,
    transfers: &[TransferUse],
    points: &HashMap<SemanticFlowPoint, Point>,
) -> Vec<OldValueDiscard> {
    use super::ownership_subplaces::place_path;
    let mut consumers = HashMap::<_, Option<&TransferUse>>::new();
    if !access.expression_assignments.is_empty() {
        for transfer in transfers {
            consumers.entry((transfer.producer, transfer.projection))
                .and_modify(|old| *old = None).or_insert(Some(transfer));
        }
    }
    let mut rows = Vec::new();
    let mut record = |places: &[PreparedPlace], previous, install, producer: Option<usize>| {
        let Some(paths) = places.iter().map(place_path).collect::<Option<Vec<_>>>()
            else { return; };
        if paths.iter().enumerate().any(|(index, path)| paths[..index].iter().any(|other| path.overlaps(other))) {
            return;
        }
        let (Some(&previous), Some(&overwritten)) = (points.get(&previous), points.get(&install))
            else { return; };
        for (projection, (place, source)) in places.iter().zip(paths).enumerate() {
            if super::ownership_specialization::concrete_policy(session, &place.ty).ok() != Some(CopyPolicy::Move) {
                continue;
            }
            let discarded = if let Some(producer) = producer {
                let Some(Some(consumer)) = consumers.get(&(producer, projection)) else { continue; };
                if !matches!(consumer.target, TransferTarget::DiscardedOutput { .. }) { continue; }
                consumer.commit
            } else {
                overwritten  // statement assignments have no previous-value receiver
            };
            rows.push(OldValueDiscard { source, previous, overwritten, discarded });
        }
    };
    for group in &access.block_assignments {
        if group.evaluations.compound.is_none() {
            record(&group.destinations, group.previous, group.install, None);
        }
    }
    for group in &access.expression_assignments {
        if group.compound.is_none() {
            record(&group.destinations, group.previous, group.install, Some(group.occurrence));
        }
    }
    rows
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct InstalledBackingMove {
    pub(super) taken: Point,
    /// In a closed statement permutation the old holders are all
    /// staged by actual RHS moves, rather than implicitly overwritten.
    pub(super) permutation: Option<Point>,
    pub(super) retained_overwrite: Option<Point>,
    pub(super) installed: Point,
    pub(super) from: super::ownership_subplaces::Path,
    pub(super) to: super::ownership_subplaces::Path,
}

#[derive(Debug)]
pub(super) struct BackingMoves {
    pub(super) holders: Vec<super::ownership_subplaces::Path>,
    pub(super) installed: Vec<InstalledBackingMove>,
    /// Sites that require an assignment, escaped return, indirect
    /// qualifier, or call-boundary proof before deallocation can be
    /// planned through them.
    pub(super) unresolved: BTreeSet<usize>,
}

/// A statement group can forward all old backing without releasing
/// any of its overwritten positions iff the real staged moves form a
/// closed permutation of pairwise disjoint direct paths. Expression
/// groups publish old values and need a different proof.
fn assignment_permutations(
    facts: &LocalOriginFacts,
    moves: &[MoveCandidate],
    uncertain: &BTreeSet<usize>,
) -> HashMap<usize, super::ownership_subplaces::Path> {
    use super::ownership_subplaces::{place_path, Path};
    let mut replacements = BTreeMap::<Point, Vec<(usize, &PreparedPlace)>>::new();
    for (index, transfer) in facts.transfers.iter().enumerate() {
        if let TransferTarget::Assignment { previous, destination } = &transfer.target {
            if matches!(facts.point_anchors[previous.0],
                SemanticFlowPoint::PreviousValues(SemanticAssignmentSite::Block { .. }))
            {
                replacements.entry(*previous).or_default().push((index, destination));
            }
        }
    }
    let mut taken = HashMap::<usize, Option<Path>>::new();
    for (index, row) in moves.iter().enumerate() {
        let mut targets = row.destinations.iter();
        let Some(&only) = targets.next() else { continue; };
        if targets.next().is_some() || uncertain.contains(&index) { continue; }
        let Some(path) = place_path(&row.place) else { continue; };
        taken.entry(only).and_modify(|old| *old = None).or_insert(Some(path));
    }
    let mut established = HashMap::new();
    for destinations in replacements.into_values() {
        let mut rows = Vec::new();
        let mut sources = HashSet::new();
        for (index, place) in &destinations {
            let Some((source, target)) = taken.get(index).and_then(Option::as_ref).zip(place_path(place))
                else { break; };
            if !sources.insert(source.clone()) || rows.iter().any(|(_, prior): &(usize, Path)| prior.overlaps(&target)) {
                break;
            }
            rows.push((*index, target));
        }
        if rows.len() == destinations.len() && rows.iter().all(|(_, target)| sources.contains(target)) {
            established.extend(rows);
        }
    }
    established
}

/// The resource's path is transported independently of its aggregate
/// container and the storage of neighboring fields. Keep actual take
/// and install points for D-0028; this is not a runtime copy.
pub(super) fn installed_backing_moves(
    initial: super::ownership_subplaces::Path,
    facts: &LocalOriginFacts,
    moves: &[MoveCandidate],
    uncertain: &BTreeSet<usize>,
) -> BackingMoves {
    use super::ownership_subplaces::{place_path, Path};
    let mut by_storage = HashMap::<_, Vec<_>>::new();
    let mut opaque = BTreeSet::new();
    for (index, row) in moves.iter().enumerate() {
        match &row.place.root {
            PlaceRoot::Storage(storage) => by_storage.entry(storage).or_default().push((index, row)),
            _ => { opaque.insert(index); }
        }
    }
    let permutations = assignment_permutations(facts, moves, uncertain);
    let mut old_value_receivers = HashMap::<_, Vec<_>>::new();
    for row in &facts.old_value_backing_moves {
        if let Some(storage) = row.from.storage_root() {
            old_value_receivers.entry(storage).or_default().push(row);
        }
    }
    let mut result = BackingMoves { holders: Vec::new(), installed: Vec::new(), unresolved: opaque };
    let mut work = vec![initial];
    let mut seen = HashSet::new();
    while let Some(path) = work.pop() {
        if !seen.insert(path.clone()) { continue; }
        result.holders.push(path.clone());
        let Some(storage) = path.storage_root() else { continue; };
        for &old in old_value_receivers.get(storage).into_iter().flatten() {
            let Some(target) = path.relocated(&old.from, old.into.clone()) else { continue; };
            result.installed.push(InstalledBackingMove { taken: old.previous, installed: old.installed,
                permutation: None, retained_overwrite: Some(old.overwritten), from: path.clone(), to: target.clone() });
            work.push(target);
        }
        for &(index, row) in by_storage.get(storage).into_iter().flatten() {
            let Some(source) = place_path(&row.place) else { result.unresolved.insert(index); continue; };
            if !path.overlaps(&source) { continue; }
            let mut destinations = row.destinations.iter();
            let Some((&id, channel)) = destinations.next().and_then(|id| facts.transfers.get(*id).map(|row| (id, row)))
                else { result.unresolved.insert(index); continue; };
            if destinations.next().is_some() || uncertain.contains(&index) {
                result.unresolved.insert(index);
                continue;
            }
            let (receiving, permutation) = match &channel.target {
                TransferTarget::Binding(receiver) => (Path::stored(receiver), None),
                TransferTarget::Assignment { previous, .. } if permutations.contains_key(&id) =>
                    (permutations[&id].clone(), Some(*previous)),
                _ => {
                    if path.relocated(&source, Path::stored(storage)).is_some() { result.unresolved.insert(index); }
                    continue;
                }
            };
            let Some(target) = path.relocated(&source, receiving) else { continue; };
            result.installed.push(InstalledBackingMove { taken: row.at, installed: channel.commit, permutation,
                retained_overwrite: None, from: path.clone(), to: target.clone() });
            work.push(target);
        }
    }
    result
}

/// Movement changes a logical storage slot, not its backing address.
/// A new owner can reuse the old allocation without becoming a use of a
/// moved slot. Pointer-relative roots still need explicit origin resolution.
fn logical_slot(place: &PreparedPlace) -> Option<(Option<&SemanticExecutionAddress>, &SemanticStorageFact)> {
    if !place.steps.iter().all(|step| matches!(step,
        PlaceStep::Field(super::SemanticProjection::Field { raw_receiver: false, .. })
        | PlaceStep::Index { .. }))
    {
        return None;
    }
    match &place.root {
        PlaceRoot::Storage(storage @ SemanticStorageFact::Local(_)) => Some((Some(&place.owner), storage)),
        PlaceRoot::Storage(storage @ SemanticStorageFact::Module(_)) => Some((None, storage)),
        _ => None,
    }
}

/// Check earlier changes only for concrete consumed places, and remove a
/// history only when an actual write covers the relevant moved subplace.
/// Partial and dynamic cases can remain candidates for a later exact proof.
pub(super) fn moved_accesses(
    facts: &LocalOriginFacts,
    solver: &Origins<'_>,
    moves: &[MoveCandidate],
    compare: &mut impl FnMut(IndexComparison<Point>) -> IndexRelation,
) -> Vec<PossibleMovedUse> {
    if moves.is_empty() {
        return Vec::new();
    }
    let rows = facts.value_sources.iter().map(|row| (row.occurrence, row)).collect::<HashMap<_, _>>();
    let mut observations = facts.places.iter().filter(|row| matches!(row.intent,
        AccessIntent::Observe | AccessIntent::Borrow(_) | AccessIntent::CallThroughPlace | AccessIntent::ExposeRawAddress))
        .map(|row| (facts.points[&row.point], row.place.clone())).collect::<Vec<_>>();
    let selectors = facts.value_sources.iter().filter_map(|row| match row.source {
        ValueSource::Projection { receiver: SemanticNode::Expression(ordinal), .. }
            if value_place(row, &facts.root, &rows).is_some() => Some(ordinal),
        _ => None,
    }).collect::<HashSet<_>>();
    for row in &facts.value_sources {
        // Reading a typed field's address does not read every sibling's
        // old value. The projected place is the authored observation.
        if selectors.contains(&row.occurrence) {
            continue;
        }
        if let Some(place) = value_place(row, &facts.root, &rows) {
            observations.push((facts.points[&row.point], place));
        }
    }
    let mut known = HashMap::<_, Vec<_>>::new();
    let mut indirect = Vec::new();
    for (index, (_, place)) in observations.iter().enumerate() {
        if let Some(slot) = logical_slot(place) {
            known.entry(slot).or_default().push(index);
        } else {
            indirect.push(index);
        }
    }
    let installs = facts.bindings.iter().filter(|site| site.initializes_value)
        .map(|site| (site.success_edge.map_or(site.install, |edge| facts.graph.edges[edge].from),
            site.success_edge, PreparedPlace {
            owner: facts.root.clone(), root: PlaceRoot::Storage(site.storage.clone()),
            steps: Vec::new(), ty: site.ty.clone(),
        })).collect::<Vec<_>>();
    let mut writes = HashMap::<_, Vec<_>>::new();
    for row in facts.places.iter().filter(|row| row.intent == AccessIntent::Write) {
        writes.entry(facts.points[&row.point]).or_default().push((None, &row.place));
    }
    for (point, guarded, place) in &installs {
        writes.entry(*point).or_default().push((*guarded, place));
    }
    let mut result = Vec::new();
    for (moved, event) in moves.iter().enumerate() {
        let direct = logical_slot(&event.place);
        let candidates = direct.is_none().then_some(0..observations.len()).into_iter().flatten().chain(
            direct.into_iter().flat_map(|slot|
                known.get(&slot).into_iter().flatten().chain(&indirect).copied()));
        for index in candidates {
            let (point, access) = &observations[index];
            let overlap = ownership_prepare::relate_direct_places(&event.place, access,
                |left, right| if solver.can_reissue(event.at) || solver.can_reissue(*point) {
                    IndexRelation::Unknown
                } else {
                    compare(IndexComparison { at: *point, left: (event.at, left), right: (*point, right) })
                });
            let relevant = match overlap {
                PlaceRelation::Disjoint => continue,
                PlaceRelation::Unknown => None,
                PlaceRelation::Equal => Some((access, *point)),
                PlaceRelation::AncestorOverlap if event.place.steps.len() <= access.steps.len() => Some((access, *point)),
                PlaceRelation::AncestorOverlap => Some((&event.place, event.at)),
            };
            let reaches = solver.reaches_after_without_edge(event.at, *point, |edge, prior| relevant.is_some_and(|(relevant, frozen)| {
                writes.get(&prior).into_iter().flatten().any(|&(guarded, write)| {
                    if guarded.is_some_and(|required| required != edge) { return false; }
                    let relationship = ownership_prepare::relate_direct_places(write, relevant,
                        |left, right| if solver.can_reissue(prior) || solver.can_reissue(frozen) {
                            IndexRelation::Unknown
                        } else {
                            compare(IndexComparison { at: prior, left: (prior, left), right: (frozen, right) })
                        });
                    relationship == PlaceRelation::Equal
                        || (relationship == PlaceRelation::AncestorOverlap && write.steps.len() < relevant.steps.len())
                })
            }));
            if reaches {
                result.push(PossibleMovedUse { moved, observation: *point, access: access.clone(), overlap });
            }
        }
    }
    result
}
