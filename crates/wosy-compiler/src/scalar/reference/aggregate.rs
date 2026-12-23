use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct AggregateObservationMode {
    literal: bool,
    legacy: bool,
}

#[derive(Default)]
pub(super) struct AggregateFlowFacts {
    pub(super) allocations: BTreeMap<ReferenceBindingId, CfgPointId>,
    pub(super) allocation_slots: BTreeMap<CfgPointId, (usize, usize)>,
    pub(super) literal_array_bind: Option<LiteralArrayBind>,
    pub(super) widened_literal_factory: bool,
    pub(super) literal_array_write: Option<LiteralArrayWrite>,
    pub(super) literal_array_writer: Option<BlockOrdinal>,
    pub(super) literal_array_other_writer: Option<BlockOrdinal>,
    pub(super) literal_array_other_write: Option<LiteralArrayWrite>,
    pub(super) literal_array_unit: Option<LiteralArrayUnit>,
    pub(super) literal_array_value: Option<(CfgPointId, OccurrenceOrdinal)>,
    pub(super) literal_array_index_output: Option<ReturnedArrayIndex>,
    pub(super) array_length_calls: BTreeMap<CfgPointId, OccurrenceOrdinal>,
    pub(super) literal_array_extent_output: Option<(CfgPointId, OccurrenceOrdinal)>,
    pub(super) views: BTreeMap<CfgPointId, CfgPointId>,
    pub(super) plain_literals: BTreeSet<CfgPointId>,
    pub(super) carrier_literals: BTreeSet<CfgPointId>,
    pub(super) scalar_cells: BTreeSet<CfgPointId>,
    pub(super) raw_addresses: BTreeMap<CfgPointId, (ReferenceBindingId, bool)>,
    pub(super) opaque_container_inputs: BTreeMap<CfgPointId, Vec<CfgPointId>>,
    pub(super) structured_local_candidates: BTreeMap<CfgPointId, OccurrenceOrdinal>,
    pub(super) receipt_loan_read_calls: BTreeMap<CfgPointId, (CfgPointId, OccurrenceOrdinal)>,
    pub(super) receipt_loan_sinks: BTreeMap<CfgPointId, Vec<CfgPointId>>,
    pub(super) receipt_loan_address_sinks: BTreeMap<CfgPointId, ReferenceBindingId>,
    pub(super) receipt_loan_forwarding: BTreeMap<CfgPointId, Vec<CfgPointId>>,
    pub(super) raw_formals: BTreeMap<usize, ReferenceBindingId>,
    pub(super) raw_calls: BTreeMap<CfgPointId, (Vec<usize>, bool)>,
    pub(super) read_consumers: BTreeSet<CfgPointId>,
    pub(super) read_fields: BTreeMap<usize, ScalarStructFieldId>,
    pub(super) read_calls: BTreeMap<CfgPointId, ReadCall>,
    pub(super) raw_nulls: BTreeSet<CfgPointId>,
    pub(super) plain_aliases: BTreeMap<CfgPointId, ReferenceBindingId>,
    pub(super) literals: BTreeMap<CfgPointId, Vec<(OccurrenceOrdinal, CfgPointId)>>,
    pub(super) installations: BTreeMap<CfgPointId, (CfgPointId, BlockPosition)>,
    receipt_aliases: BTreeSet<CfgPointId>,
    pub(super) calls: BTreeMap<CfgPointId, OccurrenceOrdinal>,
    pub(super) multi_forwarder: bool,
    pub(super) multi_owner_calls: BTreeMap<CfgPointId, (OccurrenceOrdinal, usize)>,
    pub(super) multi_owner_projections: BTreeMap<CfgPointId, (CfgPointId, usize)>,
    pub(super) secondary_owner_calls: BTreeSet<CfgPointId>,
    mixed_arm_projection: Option<MixedArmProjection>,
    pub(super) secondary_owner_outputs: BTreeMap<CfgPointId, CfgPointId>,
    pub(super) projected_reads: BTreeMap<CfgPointId, bool>,
    pub(super) receipt_scalar_field_writes: BTreeMap<CfgPointId, (OccurrenceOrdinal, OccurrenceOrdinal)>,
    pub(super) scalar_receipt_reads: BTreeSet<CfgPointId>,
    pub(super) scope_exits: BTreeMap<CfgPointId, BlockOrdinal>,
    pub(super) formals: BTreeMap<usize, ReferenceBindingId>,
    pub(super) input_moves: BTreeMap<CfgPointId, (OccurrenceOrdinal, BTreeMap<usize, ArgumentProvenance>)>,
    pub(super) temporary_arguments: BTreeSet<CfgPointId>,
    pub(super) conditional_formal_moves: BTreeMap<CfgPointId, CfgPointId>,
    pub(super) formal_forward_shape: Option<(CfgPointId, CfgPointId)>,
    pub(super) multi_formal_forward_shape: Option<Box<MultiFormalForwardShape>>,
    pub(super) array_formal: Option<ReferenceBindingId>,
    pub(super) array_calls: BTreeMap<CfgPointId, (OccurrenceOrdinal, CfgPointId, ReferenceBindingId)>,
    pub(super) grouped_array_projections: BTreeMap<CfgPointId, CfgPointId>,
    // Primary return value and the whole-place move that follows its evaluation.
    pub(super) array_return: Option<(CfgPointId, CfgPointId)>,
    pub(super) conditional_array_return: Option<ConditionalArrayReturn>,
    pub(super) array_installs: BTreeMap<CfgPointId, OccurrenceOrdinal>,
    pub(super) borrowed_extent_observer: Option<(CfgPointId, OccurrenceOrdinal, ByteSpan)>,
    pub(super) borrowed_extent_forward: Option<(CfgPointId, OccurrenceOrdinal)>,
    pub(super) borrowed_extent_call: Option<(CfgPointId, OccurrenceOrdinal, ByteSpan, Option<ByteSpan>)>,
    pub(super) array_formal_extent_borrows: BTreeSet<CfgPointId>,
    pub(super) neutral_array_calls: BTreeSet<CfgPointId>,
    pub(super) neutral_array_projections: BTreeMap<CfgPointId, CfgPointId>,
    pub(super) neutral_array_scalars: BTreeSet<ReferenceBindingId>,
    pub(super) array_independent_scalar_effects: BTreeSet<CfgPointId>,
    pub(super) local_array_copy_allocation: Option<CfgPointId>,
    pub(super) local_array_nulls: BTreeSet<CfgPointId>,
    pub(super) local_array_failure_arms: BTreeMap<CfgPointId, BlockOrdinal>,
    pub(super) checked_producer_arms: Vec<(CfgPointId, CheckedProducerTerminal)>,
    pub(super) checked_nullable_literals: BTreeMap<CfgPointId, ReferenceBindingId>,
    pub(super) checked_raw_null_initializers: BTreeSet<CfgPointId>,
    pub(super) passive_checked_comparisons: BTreeMap<CfgPointId, (CfgPointId, bool)>,
    pub(super) checked_raw_bindings: BTreeSet<CfgPointId>,
    pub(super) checked_backing_free_literals: BTreeSet<CfgPointId>,
    pub(super) checked_producer_nonlocal_installs: BTreeSet<CfgPointId>,
}

#[derive(Clone, Copy)]
pub(super) struct ConditionalInputRegion {
    pub(super) expression: OccurrenceOrdinal,
    pub(super) branch: CfgPointId,
    pub(super) entries: [CfgPointId; 2],
    pub(super) terminals: [CfgPointId; 2],
    pub(super) join: CfgPointId,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ConditionalPath {
    Outside,
    Spine,
    Arm { fork: usize, side: usize },
}

// Walk each authored region once. Dense labels associate an arm point with
// its exact enclosing fork; parent links also identify the root-spine fork.
#[derive(Clone, Copy)]
struct CertifiedInputFork {
    region: ConditionalInputRegion,
    parent: Option<(usize, usize)>,
}


struct ConditionalInputCertificate {
    paths: Vec<ConditionalPath>,
    forks: Vec<CertifiedInputFork>,
    lexical_scopes: BTreeMap<usize, (CfgPointId, CfgPointId)>,
}

fn linear_successor(points: &[ReferenceFlowPoint], from: CfgPointId) -> Option<CfgPointId> {
    let [next] = points[from.0].successors.as_slice() else { return None };
    (*next > from).then_some(*next)
}

impl ConditionalInputCertificate {
    fn build(
        points: &[ReferenceFlowPoint], regions: &BTreeMap<CfgPointId, ConditionalInputRegion>,
        barriers: &BTreeSet<CfgPointId>,
    ) -> Self {
        let mut certificate = Self {
            paths: vec![ConditionalPath::Outside; points.len()],
            forks: Vec::new(),
            lexical_scopes: BTreeMap::new(),
        };
        let mut entries = BTreeMap::<usize, CfgPointId>::new();
        for point in points {
            match point.kind {
                CfgPointKind::ScopeEnter => { entries.insert(point.scope.0, point.id); }
                CfgPointKind::ScopeExit => {
                    if let Some(entry) = entries.remove(&point.scope.0) {
                        certificate.lexical_scopes.insert(point.scope.0, (entry, point.id));
                    }
                }
                _ => {}
            }
        }
        let mut point = points[0].id;
        loop {
            if barriers.contains(&point) { break; }
            certificate.paths[point.0] = ConditionalPath::Spine;
            if let Some(next) = linear_successor(points, point) {
                point = next;
                continue;
            }
            let Some(region) = regions.get(&point) else { break };
            let certified = certificate.forks.len();
            if !certificate.certify_fork(points, regions, barriers, region, points[point.0].scope) {
                // Partially walked descendants cannot authorize a transfer.
                certificate.forks.truncate(certified);
                break;
            }
            point = region.join;
        }
        certificate
    }

    fn certify_fork(
        &mut self, points: &[ReferenceFlowPoint], regions: &BTreeMap<CfgPointId, ConditionalInputRegion>,
        barriers: &BTreeSet<CfgPointId>, region: &ConditionalInputRegion, scope: ReferenceScopeId,
    ) -> bool {
        enum Step {
            Fork { region: ConditionalInputRegion, scope: ReferenceScopeId, parent: Option<(usize, usize)> },
            Arm { point: CfgPointId, end: CfgPointId, fork: usize, side: usize },
        }
        // Resume the current arm at the child join, after both child arms have
        // been walked. The LIFO order keeps parents ahead of their descendants
        // in the certificate and the first arm ahead of its sibling.
        let mut pending = vec![Step::Fork { region: *region, scope, parent: None }];
        while let Some(step) = pending.pop() {
            match step {
                Step::Fork { region, scope, parent } => {
                    if points[region.branch.0].scope != scope || points[region.join.0].scope != scope
                        || region.branch >= region.join
                        || points[region.branch.0].successors.as_slice() != region.entries
                    {
                        return false;
                    }
                    let fork = self.forks.len();
                    self.forks.push(CertifiedInputFork { region, parent });
                    for side in [1, 0] {
                        let entry = region.entries[side];
                        let end = region.terminals[side];
                        if side == 1 && entry == region.join && end == region.branch {
                            continue; // A Unit conditional's implicit else is the direct bypass.
                        }
                        let arm_scope = points[entry.0].scope;
                        if entry <= region.branch || entry >= region.join || end >= region.join
                            || arm_scope == scope || points[end.0].scope != arm_scope
                            || points[end.0].successors.as_slice() != [region.join]
                        {
                            return false;
                        }
                        pending.push(Step::Arm { point: entry, end, fork, side });
                    }
                }
                Step::Arm { mut point, end, fork, side } => loop {
                    if point > end || barriers.contains(&point) || self.paths[point.0] != ConditionalPath::Outside {
                        return false;
                    }
                    self.paths[point.0] = ConditionalPath::Arm { fork, side };
                    if point == end { break; }
                    if let Some(next) = linear_successor(points, point) {
                        point = next;
                    } else if let Some(child) = regions.get(&point) {
                        if child.join > end { return false; }
                        pending.push(Step::Arm { point: child.join, end, fork, side });
                        pending.push(Step::Fork {
                            region: *child, scope: points[point.0].scope, parent: Some((fork, side)),
                        });
                        break;
                    } else {
                        return false;
                    }
                },
            }
        }
        true
    }

    fn consuming_arm(
        &self, points: &[ReferenceFlowPoint], producer: CfgPointId, consumer: CfgPointId, exit: Option<CfgPointId>,
    ) -> Option<(usize, usize, usize)> {
        let owner_scope = points[producer.0].scope;
        let ConditionalPath::Arm { fork, side } = self.paths[consumer.0] else { return None };
        let candidate = self.forks.get(fork)?;
        if points[consumer.0].scope != points[candidate.region.entries[side].0].scope {
            return None;
        }
        let mut boundary = fork;
        while points[self.forks[boundary].region.branch.0].scope != owner_scope {
            boundary = self.forks[boundary].parent?.0;
        }
        let region = self.forks[boundary].region;
        let path = self.paths[region.branch.0];
        if producer >= region.branch || path == ConditionalPath::Outside || self.paths[producer.0] != path
            || exit.is_some_and(|exit| region.join > exit || points[exit.0].scope != owner_scope
                || self.paths[exit.0] != path)
        {
            return None;
        }
        if owner_scope != points[0].scope {
            let &(scope_entry, scope_exit) = self.lexical_scopes.get(&owner_scope.0)?;
            if scope_entry >= producer || region.join >= scope_exit
                || self.paths[scope_entry.0] != path || self.paths[scope_exit.0] != path
                || exit.is_some_and(|exit| exit != scope_exit)
            {
                return None;
            }
        }
        Some((fork, side, boundary))
    }

    #[cfg(test)]
    fn merge_transfers(
        &self, first: (usize, usize, usize), second: Option<(usize, usize, usize)>,
    ) -> Option<Vec<(usize, [ReceiptGate; 2])>> {
        self.merge_all_transfers(std::iter::once(first).chain(second))
    }

    fn merge_all_transfers(
        &self, mut transfers: impl Iterator<Item = (usize, usize, usize)>,
    ) -> Option<Vec<(usize, [ReceiptGate; 2])>> {
        type Gates = [ReceiptGate; 2];
        let first = transfers.next()?;
        // Authored alternatives compose from child to parent. Distinct
        // transfers may coexist only on disjoint branch paths.
        let mut pending = BTreeMap::<usize, Gates>::new();
        let set = |(fork, side): (usize, usize), gate, pending: &mut BTreeMap<usize, Gates>| {
            let slot = pending.entry(fork).or_default().get_mut(side)?;
            if *slot != ReceiptGate::Retained { return None; }
            *slot = gate;
            Some(())
        };
        set((first.0, first.1), ReceiptGate::Transferred, &mut pending)?;
        for (fork, side, boundary) in transfers {
            if first.2 != boundary { return None; }
            set((fork, side), ReceiptGate::Transferred, &mut pending)?;
        }
        let mut merges = Vec::new();
        while let Some((fork, gates)) = pending.pop_last() {
            let propagated = if gates[0] == gates[1] { gates[0] } else { ReceiptGate::Guard(fork) };
            merges.push((fork, gates));
            if fork != first.2 {
                let parent = self.forks.get(fork)?.parent?;
                if parent.0 >= fork { return None; }
                set(parent, propagated, &mut pending)?;
            }
        }
        Some(merges)
    }
}

#[cfg(test)]
#[test]
fn unit_input_receipt_requires_a_dominating_producer_and_an_exact_then_path() {
    let source = SourceIdentity::new("project".into(), "package".into(), "metadata".into(), "r1".into());
    let span = ByteSpan::new(0, 1);
    let point = |id, scope, successors: &[usize]| ReferenceFlowPoint {
        id: CfgPointId(id), kind: CfgPointKind::Join,
        source_span: SourceSpan::new(source.clone(), span),
        scope: ReferenceScopeId(scope), possible_origins: None,
        successors: successors.iter().copied().map(CfgPointId).collect(),
    };
    let mut points = [
        point(0, 0, &[1]), point(1, 0, &[2]), point(2, 0, &[3, 7]),
        point(3, 1, &[4]), point(4, 1, &[5]), point(5, 1, &[6]),
        point(6, 1, &[7]), point(7, 0, &[8]), point(8, 0, &[]),
    ];
    let region = ConditionalInputRegion {
        expression: OccurrenceOrdinal(1), branch: CfgPointId(2),
        entries: [CfgPointId(3), CfgPointId(7)], terminals: [CfgPointId(6), CfgPointId(2)],
        join: CfgPointId(7),
    };
    let proves = |points: &[ReferenceFlowPoint]| {
        let regions = BTreeMap::from([(region.branch, region)]);
        ConditionalInputCertificate::build(points, &regions, &BTreeSet::new())
            .consuming_arm(points, CfgPointId(1), CfgPointId(4), Some(CfgPointId(8))) == Some((0, 0, 0))
    };
    assert!(proves(&points));
    points[0].successors.push(CfgPointId(2));
    assert!(!proves(&points));
    points[0].successors.pop();
    points[3].successors.push(CfgPointId(5));
    assert!(!proves(&points));
    points[3].successors.pop();
    points[6].successors[0] = CfgPointId(8);
    assert!(!proves(&points));
}

#[cfg(test)]
#[test]
fn conditional_input_spine_distinguishes_arms_and_producer_epochs() {
    let source = SourceIdentity::new("project".into(), "package".into(), "metadata".into(), "r1".into());
    let span = ByteSpan::new(0, 1);
    let point = |id, scope, successors: &[usize]| ReferenceFlowPoint {
        id: CfgPointId(id), kind: CfgPointKind::Join,
        source_span: SourceSpan::new(source.clone(), span),
        scope: ReferenceScopeId(scope), possible_origins: None,
        successors: successors.iter().copied().map(CfgPointId).collect(),
    };
    let points = [
        point(0, 0, &[1]), point(1, 0, &[2]), point(2, 0, &[3, 4]),
        point(3, 1, &[5]), point(4, 2, &[5]), point(5, 0, &[6]),
        point(6, 0, &[7]), point(7, 0, &[8, 9]), point(8, 3, &[10]),
        point(9, 4, &[10]), point(10, 0, &[11]), point(11, 0, &[]),
    ];
    let region = |expression, branch, entries: [usize; 2], join| ConditionalInputRegion {
        expression: OccurrenceOrdinal(expression), branch: CfgPointId(branch),
        entries: entries.map(CfgPointId), terminals: entries.map(CfgPointId), join: CfgPointId(join),
    };
    let regions = BTreeMap::from([
        (CfgPointId(2), region(1, 2, [3, 4], 5)),
        (CfgPointId(7), region(2, 7, [8, 9], 10)),
    ]);
    let certificate = ConditionalInputCertificate::build(&points, &regions, &BTreeSet::new());
    let arm = |producer, consumer, exit| certificate.consuming_arm(
        &points, CfgPointId(producer), CfgPointId(consumer), Some(CfgPointId(exit)),
    );
    assert_eq!(arm(1, 3, 11), Some((0, 0, 0)));
    assert_eq!(arm(6, 8, 11), Some((1, 0, 1)));
    assert_eq!(arm(6, 9, 11), Some((1, 1, 1)));
    assert_eq!(arm(6, 3, 11), None);
    assert_eq!(arm(3, 8, 11), None);
    assert_eq!(arm(1, 8, 5), None);
}

#[cfg(test)]
#[test]
fn nested_conditional_input_coverage_rejects_overlapping_or_opaque_arms() {
    let source = SourceIdentity::new("project".into(), "package".into(), "metadata".into(), "r1".into());
    let span = ByteSpan::new(0, 1);
    let point = |id, scope, successors: &[usize]| ReferenceFlowPoint {
        id: CfgPointId(id), kind: CfgPointKind::Join,
        source_span: SourceSpan::new(source.clone(), span),
        scope: ReferenceScopeId(scope), possible_origins: None,
        successors: successors.iter().copied().map(CfgPointId).collect(),
    };
    let points = [
        point(0, 0, &[1]), point(1, 0, &[2]), point(2, 0, &[3, 8]),
        point(3, 1, &[4]), point(4, 1, &[5, 6]), point(5, 3, &[7]),
        point(6, 4, &[7]), point(7, 1, &[10]), point(8, 2, &[9]),
        point(9, 2, &[10]), point(10, 0, &[11]), point(11, 0, &[]),
    ];
    let region = |expression, branch, entries: [usize; 2], terminals: [usize; 2], join| ConditionalInputRegion {
        expression: OccurrenceOrdinal(expression), branch: CfgPointId(branch),
        entries: entries.map(CfgPointId), terminals: terminals.map(CfgPointId), join: CfgPointId(join),
    };
    let regions = BTreeMap::from([
        (CfgPointId(2), region(1, 2, [3, 8], [7, 9], 10)),
        (CfgPointId(4), region(2, 4, [5, 6], [5, 6], 7)),
    ]);
    let arm = |certificate: &ConditionalInputCertificate, consumer| certificate.consuming_arm(
        &points, CfgPointId(1), CfgPointId(consumer), Some(CfgPointId(11)),
    );
    let certificate = ConditionalInputCertificate::build(&points, &regions, &BTreeSet::new());
    assert_eq!(arm(&certificate, 5), Some((1, 0, 0)));
    assert_eq!(arm(&certificate, 6), Some((1, 1, 0)));
    assert_eq!(certificate.merge_transfers((1, 0, 0), Some((1, 1, 0))), Some(vec![
        (1, [ReceiptGate::Transferred, ReceiptGate::Transferred]),
        (0, [ReceiptGate::Transferred, ReceiptGate::Retained]),
    ]));
    assert!(certificate.merge_transfers((0, 0, 0), Some((1, 0, 0))).is_none());
    let opaque = ConditionalInputCertificate::build(&points, &regions, &BTreeSet::from([CfgPointId(4)]));
    assert_eq!(arm(&opaque, 5), None);
    assert_eq!(arm(&opaque, 9), None);
}

#[cfg(test)]
#[test]
fn conditional_input_merges_follow_authored_nesting_and_ignore_serial_forks() {
    let source = SourceIdentity::new("project".into(), "package".into(), "metadata".into(), "r1".into());
    let span = ByteSpan::new(0, 1);
    let point = |id, scope| ReferenceFlowPoint {
        id: CfgPointId(id), kind: CfgPointKind::Join,
        source_span: SourceSpan::new(source.clone(), span),
        scope: ReferenceScopeId(scope), possible_origins: None, successors: Vec::new(),
    };
    let chain = |depth, serial| {
        let mut points = vec![point(0, 0), point(1, 0)];
        points[0].successors.push(CfgPointId(1));
        let mut regions = BTreeMap::new();
        let mut tail = CfgPointId(1);
        let mut last_consumer = tail;
        for _ in 0..serial {
            let first = points.len();
            for scope in 0..=depth {
                let id = points.len();
                points.push(point(id, scope));
            }
            let consumer = points.len() - 1;
            last_consumer = CfgPointId(consumer);
            let mut then_end = last_consumer;
            for scope in (0..depth).rev() {
                let branch = CfgPointId(first + scope);
                let then_entry = CfgPointId(branch.0 + 1);
                let join = CfgPointId(points.len());
                points.push(point(join.0, scope));
                points[branch.0].successors.extend([then_entry, join]);
                points[then_end.0].successors.push(join);
                regions.insert(branch, ConditionalInputRegion {
                    expression: OccurrenceOrdinal(branch.0), branch,
                    entries: [then_entry, join], terminals: [then_end, branch], join,
                });
                then_end = join;
            }
            points[tail.0].successors.push(CfgPointId(first));
            tail = then_end;
        }
        (points, regions, last_consumer, tail)
    };
    let classify = |depth, serial| {
        let (points, regions, consumer, exit) = chain(depth, serial);
        let certificate = ConditionalInputCertificate::build(&points, &regions, &BTreeSet::new());
        certificate.consuming_arm(&points, CfgPointId(1), consumer, Some(exit))
            .and_then(|site| certificate.merge_transfers(site, None))
            .map(|merges| merges.len())
    };
    assert_eq!(classify(33, 1), Some(33));
    assert_eq!(classify(80, 1), Some(80));
    assert_eq!(classify(1, 80), Some(1));
}

#[cfg(test)]
#[test]
fn lexical_receipt_proof_stops_at_its_birth_scope_and_rejects_sibling_routes() {
    let source = SourceIdentity::new("project".into(), "package".into(), "metadata".into(), "r1".into());
    let span = ByteSpan::new(0, 1);
    let point = |id, scope, kind, successors: &[usize]| ReferenceFlowPoint {
        id: CfgPointId(id), kind, source_span: SourceSpan::new(source.clone(), span),
        scope: ReferenceScopeId(scope), possible_origins: None,
        successors: successors.iter().copied().map(CfgPointId).collect(),
    };
    use CfgPointKind::{Join, ScopeEnter, ScopeExit};
    let points = [
        point(0, 0, ScopeEnter, &[1]), point(1, 0, Join, &[2]),
        point(2, 0, Join, &[3, 10]), point(3, 1, ScopeEnter, &[4]),
        point(4, 1, Join, &[5]), point(5, 1, Join, &[6, 7]),
        point(6, 2, ScopeExit, &[8]), point(7, 3, ScopeExit, &[8]),
        point(8, 1, Join, &[9]), point(9, 1, ScopeExit, &[13]),
        point(10, 4, ScopeEnter, &[11]), point(11, 4, Join, &[12]),
        point(12, 4, ScopeExit, &[13]), point(13, 0, Join, &[14]), point(14, 0, ScopeExit, &[]),
    ];
    let region = |branch, entries: [usize; 2], terminals: [usize; 2], join| ConditionalInputRegion {
        expression: OccurrenceOrdinal(branch), branch: CfgPointId(branch),
        entries: entries.map(CfgPointId), terminals: terminals.map(CfgPointId), join: CfgPointId(join),
    };
    let regions = BTreeMap::from([
        (CfgPointId(2), region(2, [3, 10], [9, 12], 13)),
        (CfgPointId(5), region(5, [6, 7], [6, 7], 8)),
    ]);
    let certificate = ConditionalInputCertificate::build(&points, &regions, &BTreeSet::new());
    let classify = |producer, consumer, exit: Option<usize>| {
        certificate.consuming_arm(&points, CfgPointId(producer), CfgPointId(consumer), exit.map(CfgPointId))
    };
    assert_eq!(classify(1, 6, Some(14)), Some((1, 0, 0)));
    assert_eq!(classify(4, 6, Some(9)), Some((1, 0, 1)));
    assert_eq!(classify(4, 7, None), Some((1, 1, 1)));
    assert_eq!(classify(4, 6, Some(8)), None);
    assert_eq!(classify(4, 6, Some(14)), None);
    assert_eq!(classify(4, 11, None), None);
    assert_eq!(certificate.merge_transfers((1, 0, 1), Some((1, 1, 1))), Some(vec![
        (1, [ReceiptGate::Transferred, ReceiptGate::Transferred]),
    ]));
}

impl AggregateFlowFacts {
    pub(super) fn record_mixed_arm_projection(
        &mut self, conditional: OccurrenceOrdinal, owner_projection: CfgPointId, owner_lane: usize,
        blocks: [BlockOrdinal; 2], outputs: [CfgPointId; 2],
    ) {
        let slots = &self.allocation_slots;
        if slots.len() == 2 && blocks[0] != blocks[1]
            && slots.values().any(|(block, _)| *block == blocks[0].0)
            && slots.values().any(|(block, _)| *block == blocks[1].0)
        {
            self.mixed_arm_projection = Some(MixedArmProjection {
                conditional, owner_projection, owner_lane, blocks, outputs,
            });
        }
    }

    pub(super) fn seal_mixed_branch_return(
        &self, cfg: &ScalarReferenceCfg, root_returns: &[ReferenceFlowPoint], result: &mut AggregateFlowResult,
    ) {
        let Some(shape) = self.mixed_arm_projection else { return };
        let [MixedArmBacking::Exact(left), MixedArmBacking::Exact(right)] = result.mixed_arm_backings else { return };
        if left == right || !result.unsupported.is_empty() || !result.unproved_receipt_loans.is_empty() {
            return;
        }
        let Some(owner_return) = root_returns.get(shape.owner_lane).filter(|point| matches!(point.kind,
            CfgPointKind::ReturnOutput { output, value_point, checked: false }
                if output == shape.owner_lane && value_point == shape.owner_projection))
        else { return };
        let [then_point, else_point] = shape.outputs;
        if !matches!(cfg.points[shape.owner_projection.0].kind,
            CfgPointKind::ConditionalOutput { then_point: first, else_point: second }
                if first == then_point && second == else_point)
        {
            return;
        }
        let Some(owners) = result.returns.get(&owner_return.id) else { return };
        if owners.len() != 2 || !owners.contains(&Some(OwnerSource::Allocation(left)))
            || !owners.contains(&Some(OwnerSource::Allocation(right)))
        {
            return;
        }
        let [Some(&(left_block, left_item)), Some(&(right_block, right_item))] =
            [self.allocation_slots.get(&left), self.allocation_slots.get(&right)] else { return };
        if [left_block, right_block] != shape.blocks.map(|block| block.0) {
            return;
        }
        result.mixed_branch_return = Some(Box::new(MixedBranchReturn {
            shape,
            allocations: [
                BlockPosition { block: shape.blocks[0], item: left_item },
                BlockPosition { block: shape.blocks[1], item: right_item },
            ],
        }));
    }

    pub(super) fn observe_binding(
        &mut self,
        cfg: &ScalarReferenceCfg,
        point: CfgPointId,
        initializer: Option<CfgPointId>,
        allocation: bool,
        ty: &ScalarType,
        position: BlockPosition,
    ) {
        let CfgPointKind::Bind { binding } = &cfg.points[point.0].kind else {
            unreachable!("aggregate ownership binding point");
        };
        match ty {
            ScalarType::RuntimeArray { element, .. } if allocation => {
                self.allocations.insert(binding.clone(), point);
                if self.allocations.len() == 1 && ordinary_value(element) {
                    self.local_array_copy_allocation = Some(point);
                } else {
                    self.local_array_copy_allocation = None;
                }
                self.allocation_slots
                    .insert(point, (position.block.0, position.item));
            }
            ScalarType::RawPointer(_) | ScalarType::Struct(_) if !allocation => {
                if let Some(initializer) = initializer {
                    if self.local_array_copy_allocation.is_some()
                        && matches!(ty, ScalarType::RawPointer(_)) && self.checked_raw_null_initializers.contains(&initializer)
                    {
                        self.checked_raw_bindings.insert(point);
                    }
                    self.installations.insert(point, (initializer, position));
                }
            }
            ScalarType::CheckedReference { .. } if !allocation => {
                if let Some(initializer) = initializer {
                    self.installations.insert(point, (initializer, position));
                    self.receipt_aliases.insert(point);
                }
            }
            _ => {}
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FreshArrayExtent {
    Literal(u64),
    Formal,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ReplacementArrayExtent {
    Literal(u64),
    Argument { occurrence: usize },
}

/// Exact validated extent at an ordinary root allocation, not a type extent.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct LiteralArrayBind {
    pub(super) bind: CfgPointId,
    pub(super) placeholder: CfgPointId,
    pub(super) position: BlockPosition,
    pub(super) length_occurrence: OccurrenceOrdinal,
    pub(super) extent: FreshArrayExtent,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct LiteralArrayArgument {
    pub(super) read: CfgPointId,
    pub(super) occurrence: OccurrenceOrdinal,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct LiteralArrayWrite {
    pub(super) rhs: CfgPointId,
    pub(super) writer: CfgPointId,
    pub(super) producer: OccurrenceOrdinal,
    pub(super) destination: OccurrenceOrdinal,
    pub(super) argument: Option<LiteralArrayArgument>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct LiteralArrayRetained {
    pub(super) entry: CfgPointId,
    pub(super) exit: CfgPointId,
    pub(super) block: BlockOrdinal,
    pub(super) scope: ReferenceScopeId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ArrayWriterSide {
    Then,
    Else,
}

impl ArrayWriterSide {
    pub(crate) fn split<T>(self, then: T, otherwise: T) -> (T, T) {
        match self {
            Self::Then => (then, otherwise),
            Self::Else => (otherwise, then),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct LiteralArrayUnit {
    pub(super) expression: OccurrenceOrdinal,
    pub(super) condition: CfgPointId,
    pub(super) operands: Option<[CfgPointId; 2]>,
    pub(super) branch: CfgPointId,
    pub(super) writer_side: ArrayWriterSide,
    pub(super) writer_entry: CfgPointId,
    pub(super) writer_exit: CfgPointId,
    pub(super) writer_block: BlockOrdinal,
    pub(super) writer_scope: ReferenceScopeId,
    // The other arm is empty unless its exact writer is separately proved.
    pub(super) retained: Option<LiteralArrayRetained>,
    pub(super) other_write: Option<LiteralArrayWrite>,
    pub(super) join: CfgPointId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ReturnedArrayIndex {
    pub(super) first: CfgPointId,
    pub(super) read: CfgPointId,
    pub(super) output: OccurrenceOrdinal,
    pub(super) place: OccurrenceOrdinal,
    pub(super) selector: OccurrenceOrdinal,
    pub(super) owner: ByteSpan,
    pub(super) upper_bound: Option<u64>,
}

#[derive(Debug)]
pub(crate) struct ClosedReturnedArrayIndex {
    pub(crate) place: usize,
    pub(crate) selector: usize,
    pub(crate) owner: ByteSpan,
    pub(crate) address: ReturnedArrayAddress,
    pub(crate) target: ScalarTargetLayout,
    pub(crate) element: ScalarType,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ReturnedArrayAddress {
    Signed(u64),
    // The sealed default allocator result covers count * stride bytes.
    // The independently retained full-width bounds check authorizes the
    // access; Wasm's address formation must not promise signed arithmetic.
    PortableDefault,
}

#[derive(Clone, Copy, Default, PartialEq)]
enum LiteralArrayPhase {
    #[default]
    BeforeBind,
    Original,
    Read(CfgPointId),
    Moved(CfgPointId),
    Output(OccurrenceOrdinal),
    ProducerExit(OccurrenceOrdinal),
    ConditionRead,
    ConditionLiteral,
    Condition,
    Forked(CfgPointId),
    WriterOriginal,
    WriterExit(CfgPointId),
    RetainedOriginal,
    RetainedExit(CfgPointId),
    JoinedOriginal,
    JoinedFresh,
    JoinedOtherFresh,
    ArgumentRead(CfgPointId),
    Call(CfgPointId),
    Replaced,
    IndexSelector(CfgPointId),
    ExtentBorrow(CfgPointId),
    ExtentValue(CfgPointId),
    ExtentOutput,
    ExtentExit(CfgPointId),
    Finished,
    Unknown,
}

impl LiteralArrayUnit {
    fn branch_successors(&self) -> [CfgPointId; 2] {
        let retained = self.retained.map_or(self.join, |edge| edge.entry);
        let (then, otherwise) = self.writer_side.split(self.writer_entry, retained);
        [then, otherwise]
    }

    fn arrive_at_join(&self, point: CfgPointId, source: LiteralArrayPhase) -> LiteralArrayPhase {
        if point != self.join {
            return LiteralArrayPhase::Unknown;
        }
        match source {
            LiteralArrayPhase::Forked(branch) if branch == self.branch
                && self.writer_side == ArrayWriterSide::Then && self.retained.is_none() =>
                LiteralArrayPhase::JoinedOriginal,
            LiteralArrayPhase::RetainedExit(exit) if self.other_write.is_none()
                && self.retained.is_some_and(|retained| retained.exit == exit) => LiteralArrayPhase::JoinedOriginal,
            LiteralArrayPhase::WriterExit(exit) if exit == self.writer_exit => LiteralArrayPhase::JoinedFresh,
            LiteralArrayPhase::WriterExit(exit) if self.other_write.is_some()
                && self.retained.is_some_and(|other| other.exit == exit) => LiteralArrayPhase::JoinedOtherFresh,
            _ => LiteralArrayPhase::Unknown,
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum LiteralArrayRoute {
    FreshLeaf {
        allocation: LiteralArrayBind,
        output: OccurrenceOrdinal,
    },
    Replacement {
        original: LiteralArrayBind,
        write: LiteralArrayWrite,
        exit: CfgPointId,
        block: BlockOrdinal,
        unit: Option<LiteralArrayUnit>,
    },
}

pub(super) struct ConditionalArrayReturn {
    pub(super) join: CfgPointId,
    pub(super) arms: [ConditionalArrayArm; 2],
}

pub(super) struct ConditionalArrayArm {
    pub(super) exit: CfgPointId,
    pub(super) moved: CfgPointId,
    pub(super) tail_call: Option<CfgPointId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum OwnerSource {
    Allocation(CfgPointId),
    Call(CfgPointId),
    CallOutput(CfgPointId, usize),
    Formal(usize),
}

pub(super) enum CheckedProducerTerminal {
    Null(CfgPointId),
    Fresh { borrow: CfgPointId, descriptor: ReferenceBindingId },
    Unknown,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CheckedProducerBacking {
    NoDescriptor,
    FreshWithoutBacking,
    FreshWithAllocation(CfgPointId),
    FreshWithNullableAllocation(CfgPointId),
    FreshWithExplicitNullAndLiveAllocation(CfgPointId),
    Unknown,
}

impl CheckedProducerBacking {
    fn proven_allocation(self) -> Option<CfgPointId> {
        match self {
            Self::FreshWithAllocation(base) | Self::FreshWithNullableAllocation(base)
            | Self::FreshWithExplicitNullAndLiveAllocation(base) => Some(base),
            Self::NoDescriptor | Self::FreshWithoutBacking | Self::Unknown => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum ReadCall {
    Offset,
    Load,
    Direct,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ReadSource {
    Owner(usize),
    Carrier(usize),
    Formal(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Value {
    ScalarCell,
    RawFormal(usize),
    ReadOffset(ReadSource),
    RawCell { point: CfgPointId, owner: Option<usize> },
    Plain(CfgPointId),
    CheckedRawNull,
    CheckedNullDescriptor,
    View(OwnerSource),
    // A checked loan of a receipt's descriptor does not own the backing.
    ReceiptLoan { call: CfgPointId, root: CfgPointId },
    Aggregate {
        backing: OwnerSource,
        field: Option<OccurrenceOrdinal>,
    },
    Unknown,
}

impl Value {
    fn read_source(self) -> Option<ReadSource> {
        match self {
            Self::RawFormal(slot) => Some(ReadSource::Formal(slot)),
            Self::View(OwnerSource::Formal(slot)) => Some(ReadSource::Owner(slot)),
            Self::ReadOffset(source) => Some(source),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum InputOrigin {
    Owner(OwnerSource),
    Formal(usize),
    ConditionalFormal(usize),
    Immediate(CfgPointId),
    Plain(CfgPointId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum ArgumentProvenance {
    WholeMove(CfgPointId),
    Immediate(CfgPointId),
    Unmoved,
}

pub(super) fn same_runtime_array_type(left: &ScalarType, right: &ScalarType) -> bool {
    match (left, right) {
        (ScalarType::RuntimeArray { element: left, .. }, ScalarType::RuntimeArray { element: right, .. }) => {
            scalar_type_identity(left) == scalar_type_identity(right)
        }
        _ => false,
    }
}

pub(super) fn array_roundtrip_signature(parameters: &[ScalarType], outputs: &ScalarOutputSequence) -> bool {
    let Some((input @ ScalarType::RuntimeArray { .. }, rest)) = parameters.split_first() else {
        return false;
    };
    let Some((output, tail)) = outputs.outputs.split_first() else { return false };
    same_runtime_array_type(&output.ty, input)
        && rest.iter().all(|ty| ordinary_value(ty) || matches!(ty, ScalarType::Enum(_))
            || matches!(ty, ScalarType::CheckedReference { inner, .. } if ordinary_value(inner)))
        && tail.iter().all(|out| ordinary_value(&out.ty) || matches!(out.ty, ScalarType::Enum(_)))
}

pub(super) fn array_neutral_scalar(ty: &ScalarType) -> bool {
    ordinary_value(ty) || matches!(ty, ScalarType::Enum(_))
}

pub(in crate::scalar) fn neutral_array_signature(parameters: &[ScalarType], outputs: &ScalarOutputSequence) -> bool {
    array_roundtrip_signature(parameters, outputs)
        && matches!(parameters.first(), Some(ScalarType::RuntimeArray { element, .. }) if ordinary_value(element))
        && parameters[1..].iter().all(array_neutral_scalar)
}

pub(super) fn pure_widened_element(value: &ScalarExpression) -> bool {
    matches!(value, ScalarExpression::Integer { .. } | ScalarExpression::Float { .. }
        | ScalarExpression::Boolean { .. } | ScalarExpression::Char { .. })
}

fn neutral_scalar_evaluation(value: &ScalarExpression) -> bool {
    matches!(value, ScalarExpression::Boolean { .. } | ScalarExpression::Char { .. }
        | ScalarExpression::Integer { .. } | ScalarExpression::Float { .. }
        | ScalarExpression::Member { enum_tag: Some(_), .. }
        | ScalarExpression::Binary { .. } | ScalarExpression::Unary { .. })
}

pub(super) fn ordinary_formal_outputs(outputs: &[RootOutputType]) -> bool {
    match outputs {
        [] => true,
        [output] => output.ty == ScalarType::Unit || ordinary_value(&output.ty),
        _ => false,
    }
}

pub(super) fn checked_scalar_output(outputs: &[RootOutputType]) -> bool {
    matches!(outputs,
        [RootOutputType { output: 0, ty: ScalarType::CheckedReference { mutability: ScalarReferenceMutability::Shared, inner } }]
            if ordinary_value(inner))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct MixedOwnerResultLanes {
    pub(crate) owner: usize,
    pub(crate) scalar: usize,
}

pub(crate) fn mixed_owner_result_lanes(first: &ScalarType, second: &ScalarType) -> Option<MixedOwnerResultLanes> {
    match (first, second) {
        (ScalarType::Struct(_), scalar) if ordinary_value(scalar) => Some(MixedOwnerResultLanes { owner: 0, scalar: 1 }),
        (scalar, ScalarType::Struct(_)) if ordinary_value(scalar) => Some(MixedOwnerResultLanes { owner: 1, scalar: 0 }),
        _ => None,
    }
}

pub(crate) fn mixed_owned_struct_result(outputs: &ScalarOutputSequence) -> Option<MixedOwnerResultLanes> {
    let [first, second] = outputs.outputs.as_slice() else { return None };
    mixed_owner_result_lanes(&first.ty, &second.ty)
}

#[cfg(test)]
#[test]
fn mixed_owner_lanes_do_not_admit_other_result_shapes() {
    let owner = ScalarType::Struct(ScalarStructId {
        source: SourceIdentity::new("project".into(), "package".into(), "metadata".into(), "r1".into()),
        index: 0,
    });
    let scalar = ScalarType::U64;
    assert_eq!(
        mixed_owner_result_lanes(&owner, &scalar),
        Some(MixedOwnerResultLanes { owner: 0, scalar: 1 }),
    );
    assert_eq!(mixed_owner_result_lanes(&scalar, &owner), Some(MixedOwnerResultLanes { owner: 1, scalar: 0 }));
    assert!(mixed_owner_result_lanes(&owner, &owner).is_none());
    assert!(mixed_owner_result_lanes(&scalar, &scalar).is_none());
}

fn exact_local_choice_shared_borrow(
    place: &ReferencePlaceId, loan: &ReferenceLoanId, holder: &ReferenceBindingId,
    descriptor: &ScalarStructId, holder_type: &ScalarType, inner: &ScalarType,
) -> bool {
    &place.binding == holder && loan.parent.is_none() && loan.origin_place == *place
        && loan.mode == ScalarReferenceMutability::Shared
        && match (&place.place, place.projections.as_slice()) {
            (ScalarPlace::Name { .. }, []) => inner == holder_type,
            (ScalarPlace::Field { base, field: ScalarFieldReference::Resolved(field), .. },
                [ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(projection))]) =>
                matches!(base.as_ref(), ScalarPlace::Name { .. }) && &field.structure == descriptor
                    && field == projection && ordinary_value(inner),
            _ => false,
        }
}

pub(in crate::scalar) fn ordinary_value(ty: &ScalarType) -> bool {
    matches!(ty, ScalarType::Bool | ScalarType::Char | ScalarType::I8 | ScalarType::I16 | ScalarType::I32 |
        ScalarType::I64 | ScalarType::I128 | ScalarType::U8 | ScalarType::U16 | ScalarType::U32 |
        ScalarType::U64 | ScalarType::U128 | ScalarType::F32 | ScalarType::F64)
}

// Nominal Copy arguments also use the ordinary call ABI. Admit only
// fixed, passive representations: passing a checked/owning field is a
// separate input-custody protocol, not a consequence of this output.
pub(in crate::scalar) fn passive_checked_relay_argument(project: &ScalarProject, ty: &ScalarType) -> bool {
    if ordinary_value(ty) { return true; }
    if !matches!(ty, ScalarType::Struct(_) | ScalarType::Enum(_) | ScalarType::Array { .. }) { return false; }
    let mut todo = vec![ty];
    let mut verified = HashSet::new();
    while let Some(ty) = todo.pop() {
        match ty {
            ty if ordinary_value(ty) => {},
            ScalarType::Struct(id) => {
                if !verified.insert(id) { continue; }
                let Some(module) = project.modules.iter().find(|module| module.source == id.source) else { return false; };
                let Some(row) = module.structs.iter().find(|row| row.id == *id) else { return false; };
                if row.copy_policy != CopyPolicy::Copy || !module.layouts.aggregate(id).is_some_and(|layout|
                    layout.target == module.target_layout && layout.layout.is_some())
                { return false; }
                todo.extend(row.fields.iter().map(|field| &field.ty));
            }
            ScalarType::Enum(id) => {
                if !project.modules.iter().find(|module| module.source == id.source).is_some_and(|module|
                    module.enums.iter().any(|entry| entry.id == *id && entry.copy_policy == CopyPolicy::Copy))
                { return false; }
            }
            ScalarType::Array { element, .. } => todo.push(element),
            _ => return false,
        }
    }
    true
}

#[derive(Clone, Default, PartialEq)]
pub(super) struct AggregateEdgeState {
    values: BTreeMap<CfgPointId, Value>,
    earliest_value_use: Option<usize>,
    bindings:
        BTreeMap<ReferenceBindingId, (Option<Value>, ReferenceScopeId, Option<BlockPosition>)>,
    moved: BTreeSet<OwnerSource>,
    input_moves: BTreeMap<CfgPointId, InputOrigin>,
    pending_temporaries: BTreeMap<CfgPointId, ReferenceScopeId>,
    array_formal_live: bool,
    array_formal_pending: Option<CfgPointId>,
    array_return_forwarded: bool,
    array_conditional_output: Option<CfgPointId>,
    array_tail_dependency: Option<CfgPointId>,
    array_last_recommit: Option<CfgPointId>,
    array_dependencies: BTreeSet<CfgPointId>,
    local_array: Option<LocalArrayLife>,
    literal_array_phase: LiteralArrayPhase,
    literal_array_writer_arm: Option<ArrayWriterSide>,
}

#[derive(Clone, Default, PartialEq)]
struct LocalArrayLife {
    live: bool,
    pending: Option<CfgPointId>,
    invalid: bool,
    has_rebind: bool,
    viewed: bool,
    checked_producer_conflict: bool,
    checked_borrow: Option<(CfgPointId, CheckedProducerBacking)>,
}

impl AggregateEdgeState {
    fn holds_receipt(&self, points: &[ReferenceFlowPoint], call: CfgPointId, root: CfgPointId) -> bool {
        let owner = OwnerSource::Call(call);
        let Some(ReferenceFlowPoint { kind: CfgPointKind::Borrow { place, .. }, .. }) = points.get(root.0) else {
            return false;
        };
        !self.moved.contains(&owner)
            && self.bindings.get(&place.binding).is_some_and(|(value, _, _)| {
                matches!(value, Some(Value::Aggregate { backing, .. }) if *backing == owner)
            })
    }

    pub(super) fn expire_before(&mut self, successor: CfgPointId, last_use: &[usize]) {
        if self.earliest_value_use.is_none_or(|deadline| deadline >= successor.0) {
            return;
        }
        let mut earliest = None::<usize>;
        self.values.retain(|producer, _| {
            let deadline = last_use[producer.0];
            if deadline < successor.0 {
                return false;
            }
            earliest = Some(earliest.map_or(deadline, |old| old.min(deadline)));
            true
        });
        self.earliest_value_use = earliest;
    }

    fn record_value(&mut self, id: CfgPointId, value: Option<Value>, deadlines: Option<&[usize]>) {
        if let Some(deadlines) = deadlines {
            if let Some(value) = value {
                let deadline = deadlines[id.0];
                if deadline > id.0 {
                    let previous = self.values.insert(id, value);
                    debug_assert!(previous.is_none());
                    self.earliest_value_use = Some(self.earliest_value_use.map_or(deadline, |old| old.min(deadline)));
                }
            }
        } else if let Some(value) = value {
            self.values.insert(id, value);
        } else {
            self.values.remove(&id);
        }
    }

    fn forget_plain(&mut self, binding: &ReferenceBindingId) {
        if let Some((value @ Some(Value::Plain(_) | Value::CheckedRawNull | Value::CheckedNullDescriptor), _, _)) = self.bindings.get_mut(binding) {
            *value = None;
        }
    }
}

type LiveReceipt = (OwnerSource, ReferenceBindingId);

#[derive(Default)]
struct ScopeEndpoint {
    possible: BTreeMap<OwnerSource, Option<ReferenceBindingId>>,
    // None means no path has been observed, not a path with no live receipts.
    always: Option<BTreeSet<LiveReceipt>>,
}

impl ScopeEndpoint {
    fn observe(&mut self, live: BTreeSet<LiveReceipt>) {
        for (owner, binding) in &live {
            let witness = self.possible.entry(*owner).or_insert_with(|| Some(binding.clone()));
            if witness.as_ref().is_some_and(|previous| previous != binding) {
                *witness = None; // More than one binding has carried this owner at the endpoint.
            }
        }
        if let Some(always) = &mut self.always {
            always.retain(|receipt| live.contains(receipt));
        } else {
            self.always = Some(live);
        }
    }

    fn receipt(&self, owner: OwnerSource) -> Option<bool> {
        self.possible.get(&owner).map(|witness| self.always_retains(owner, witness.as_ref()))
    }

    fn always_retains(&self, owner: OwnerSource, witness: Option<&ReferenceBindingId>) -> bool {
        witness.is_some_and(|binding| self.always.as_ref()
            .is_some_and(|always| always.contains(&(owner, binding.clone()))))
    }

    fn has_conditional_unique_receipt(&self, owner: OwnerSource) -> bool {
        self.possible.get(&owner).and_then(Option::as_ref)
            .is_some_and(|binding| self.always.is_some() && !self.always_retains(owner, Some(binding)))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RecommittedArrayExtent {
    Literal(u64),
    Formal(usize),
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct ArrayReturnPath {
    dependencies: BTreeSet<CfgPointId>,
    tail_call: Option<CfgPointId>,
    last_producer: Option<CfgPointId>,
}

fn grounded_array_return_dependencies(
    body: BodyKey,
    paths: &BTreeSet<Option<ArrayReturnPath>>,
    mut resolve: impl FnMut(CfgPointId) -> Option<BodyKey>,
) -> Option<BTreeSet<BodyKey>> {
    let mut grounded = false;
    let mut dependencies = BTreeSet::new();
    for path in paths {
        let path = path.as_ref()?;
        if path.tail_call.is_some_and(|call| !path.dependencies.contains(&call))
            || path.last_producer.is_some_and(|call| !path.dependencies.contains(&call))
        {
            return None;
        }
        let mut self_call = false;
        for &point in &path.dependencies {
            let target = resolve(point)?;
            if path.tail_call == Some(point) && target != body {
                return None;
            }
            self_call |= target == body;
            dependencies.insert(target);
        }
        grounded |= path.tail_call.is_none() && !self_call;
    }
    grounded.then_some(dependencies)
}

#[derive(Default)]
struct LiteralArrayJoin {
    retained: bool,
    replaced: bool,
    other_replaced: bool,
}

impl LiteralArrayJoin {
    fn observe_exit(&mut self, phase: LiteralArrayPhase) {
        match phase {
            LiteralArrayPhase::JoinedOriginal => self.retained = true,
            LiteralArrayPhase::JoinedFresh => self.replaced = true,
            LiteralArrayPhase::JoinedOtherFresh => self.other_replaced = true,
            _ => {}
        }
    }

    fn complete(&self, dual: bool) -> bool {
        self.replaced && if dual {
            self.other_replaced && !self.retained
        } else {
            self.retained && !self.other_replaced
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum MixedArmBacking {
    #[default]
    Unseen,
    Exact(CfgPointId),
    Unproved,
}

impl MixedArmBacking {
    fn observe(&mut self, backing: Option<CfgPointId>) {
        *self = match (*self, backing) {
            (Self::Unseen, Some(point)) => Self::Exact(point),
            (Self::Exact(known), Some(point)) if known == point => Self::Exact(point),
            _ => Self::Unproved,
        };
    }
}

#[cfg(test)]
#[test]
fn mixed_arm_backing_never_recovers_from_conflicting_evidence() {
    let mut arm = MixedArmBacking::Unseen;
    arm.observe(Some(CfgPointId(1)));
    arm.observe(Some(CfgPointId(1)));
    assert_eq!(arm, MixedArmBacking::Exact(CfgPointId(1)));
    arm.observe(Some(CfgPointId(2)));
    arm.observe(Some(CfgPointId(1)));
    assert_eq!(arm, MixedArmBacking::Unproved);

    let mut arm = MixedArmBacking::Unseen;
    arm.observe(None);
    arm.observe(Some(CfgPointId(1)));
    assert_eq!(arm, MixedArmBacking::Unproved);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct MixedArmProjection {
    conditional: OccurrenceOrdinal,
    owner_projection: CfgPointId,
    owner_lane: usize,
    blocks: [BlockOrdinal; 2],
    outputs: [CfgPointId; 2],
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct MixedBranchReturn {
    shape: MixedArmProjection,
    allocations: [BlockPosition; 2],
}

// A mixed result may nominate a caller-facing owner only after its
// original backing and exact ordinary/owner lanes have been sealed.
// This same body-local witness authorizes the corresponding late route.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SealedMixedOwner {
    Allocation { lanes: MixedOwnerResultLanes, block: usize, item: usize },
    Branches { lanes: MixedOwnerResultLanes },
    Selected { lanes: MixedOwnerResultLanes, call: usize, outputs: [usize; 2] },
}

impl SealedMixedOwner {
    fn return_route(self) -> ClosedReturn {
        match self {
            Self::Allocation { block, item, .. } => ClosedReturn::Allocation { block, item },
            Self::Branches { .. } => ClosedReturn::MixedBranch,
            Self::Selected { lanes, call, outputs } => ClosedReturn::MixedSelected { lanes, call, outputs },
        }
    }
}

#[derive(Debug)]
pub(super) struct GuardedNumericExpression {
    pub(super) expression: OccurrenceOrdinal,
    pub(super) calls: Vec<(CfgPointId, OccurrenceOrdinal)>,
    pub(super) operations: Vec<GuardedNumericNode>,
}

#[derive(Debug)]
pub(super) enum GuardedNumericNode {
    Atom(u64),
    TotalUnary(u64),
    Call(OccurrenceOrdinal, usize),
    Add,
    And,
    OrXor,
    Logical,
    Select,
}

impl GuardedNumericExpression {
    fn ordinary_arithmetic_bound(&self, bound_at: impl Fn(OccurrenceOrdinal) -> Option<u64>) -> Option<u64> {
        let mut bounds = Vec::<u64>::new();
        for node in &self.operations {
            let bound = match *node {
                GuardedNumericNode::Atom(bound) => bound,
                GuardedNumericNode::TotalUnary(bound) => { bounds.pop()?; bound },
                GuardedNumericNode::Call(site, staged_arguments) => {
                    let Some(keep) = bounds.len().checked_sub(staged_arguments) else { return None; };
                    bounds.truncate(keep);
                    bound_at(site).unwrap_or(u64::MAX)
                }
                GuardedNumericNode::Add | GuardedNumericNode::And | GuardedNumericNode::OrXor | GuardedNumericNode::Logical | GuardedNumericNode::Select => {
                    let (Some(right), Some(left)) = (bounds.pop(), bounds.pop()) else { return None; };
                    match node {
                        GuardedNumericNode::Add => {
                            let Some(sum) = left.checked_add(right) else { return None; };
                            sum
                        }
                        GuardedNumericNode::And => left.min(right),
                        GuardedNumericNode::Logical => 1,
                        GuardedNumericNode::Select => {
                            if bounds.pop().is_none() { return None; }
                            left.max(right)
                        },
                        GuardedNumericNode::OrXor => {
                            // Most-significant possible set bit bounds both.
                            u64::MAX.checked_shr((left | right).leading_zeros()).unwrap_or(0)
                        }
                        _ => unreachable!(),
                    }
                }
            };
            bounds.push(bound);
        }
        let [bound] = bounds.as_slice() else { return None; };
        Some(*bound)
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum OrdinaryArrayDestination {
    Declaration(ByteSpan),
    Replace { destination: OccurrenceOrdinal, install: CfgPointId, declaration: ByteSpan },
}

pub(super) type OrdinaryArrayReceiver = (
    OccurrenceOrdinal, OrdinaryArrayDestination, Vec<(CfgPointId, OccurrenceOrdinal)>,
);

#[derive(Default)]
pub(super) struct AggregateFlowResult {
    pub(super) exclusive_join_moves: BTreeMap<CfgPointId, ExclusiveCheckedJoin>,
    selected_mixed: Option<LocalReceiptChoice>,
    pub(super) local_choice_reader_calls: BTreeMap<CfgPointId, (CfgPointId, OccurrenceOrdinal)>,
    pub(super) conditional_input_regions: BTreeMap<CfgPointId, ConditionalInputRegion>,
    pub(super) conditional_input_barriers: BTreeSet<CfgPointId>,
    structured_local_backings: BTreeMap<usize, Option<(CfgPointId, CfgPointId)>>,
    direct_receipt_bindings: BTreeMap<CfgPointId, (CfgPointId, ReferenceBindingId)>,
    scalar_receipt_writes: BTreeMap<CfgPointId, Option<(OccurrenceOrdinal, OccurrenceOrdinal, CfgPointId)>>,
    immediate_receipt_reads: BTreeMap<CfgPointId, Option<(OccurrenceOrdinal, CfgPointId, CfgPointId)>>,
    literal_array_route: Option<LiteralArrayRoute>,
    literal_array_unknown: bool,
    pub(super) literal_array_index_required: Option<ReturnedArrayIndex>,
    pub(super) literal_array_extent_required: Option<OccurrenceOrdinal>,
    pub(super) literal_array_extent_owner: Option<ByteSpan>,
    pub(super) rebound_extent_dependencies: BTreeMap<usize, BTreeSet<usize>>,
    literal_array_join: LiteralArrayJoin,
    pub(super) checked_backing_forward_candidate: Option<(OccurrenceOrdinal, CfgPointId, CfgPointId)>,
    pub(super) checked_backing_forward: Option<(OccurrenceOrdinal, CfgPointId)>,
    pub(super) checked_backing_assignment: Option<(usize, usize, CfgPointId)>,
    pub(super) passive_descriptor_read: Option<Box<PassiveDescriptorRead>>,
    pub(super) checked_producer_blocks: BTreeMap<CfgPointId, usize>,
    pub(super) scalar_descriptor_assignment: Option<(usize, usize, usize)>,
    pub(super) checked_producer_backing: BTreeMap<CfgPointId, CheckedProducerBacking>,
    pub(super) checked_producer_sources: Vec<(CfgPointId, CheckedProducerTerminal)>,
    pub(super) checked_producer_authoritative: bool,
    pub(super) array_invalid: bool,
    pub(super) array_neutral: bool,
    pub(super) array_extent_flow_safe: bool,
    pub(super) grouped_scratch_extent: bool,
    pub(super) widened_literal_factory: Option<(ByteSpan, OccurrenceOrdinal)>,
    pub(super) widened_join_arms: BTreeMap<usize, ByteSpan>,
    pub(super) widened_fixed_copies: BTreeMap<(u32, u32), (ByteSpan, u64)>,
    pub(super) widened_join_replacements: BTreeMap<usize, (usize, CfgPointId, ByteSpan)>,
    pub(super) widened_join_receivers: BTreeSet<(u32, u32)>,
    pub(super) widened_rebinds: BTreeMap<usize, ClosedWidenedRebind>,
    pub(super) borrowed_extent_observer: Option<(CfgPointId, OccurrenceOrdinal, ByteSpan)>,
    pub(super) borrowed_extent_forward: Option<(CfgPointId, OccurrenceOrdinal)>,
    pub(super) borrowed_extent_call: Option<(CfgPointId, OccurrenceOrdinal, ByteSpan, Option<ByteSpan>)>,
    pub(super) array_formal_extent_required: bool,
    pub(super) fixed_copy_owning_arguments: BTreeMap<usize, u64>,
    pub(super) ordinary_fallible_call_candidates: Vec<OccurrenceOrdinal>,
    pub(super) fallible_call_initializers: Vec<(CfgPointId, OccurrenceOrdinal)>,
    pub(super) fallible_call_expressions: Vec<GuardedNumericExpression>,
    pub(super) owning_scalar_tail_entry: Option<CfgPointId>,
    pub(super) guarded_array_returns: Vec<(OccurrenceOrdinal, Vec<(CfgPointId, OccurrenceOrdinal)>)>,
    pub(super) ordinary_array_receivers: Vec<OrdinaryArrayReceiver>,
    pub(super) ordinary_array_extent_demands: HashSet<OccurrenceOrdinal>,
    pub(super) ordinary_array_index_demands: HashSet<OccurrenceOrdinal>,
    pub(super) ordinary_array_incompatible_uses: HashSet<OccurrenceOrdinal>,
    pub(super) guarded_array_producer_choice: Option<(OccurrenceOrdinal, Vec<(CfgPointId, OccurrenceOrdinal)>)>,
    pub(super) ordinary_fallible_expressions: Vec<(Option<OccurrenceOrdinal>, Vec<GuardedNumericExpression>)>,
    pub(super) widened_owning_receives: Vec<(CfgPointId, OccurrenceOrdinal, ByteSpan, ByteSpan, Option<(CfgPointId, usize)>)>,
    pub(super) widened_owning_roundtrip: Option<(OccurrenceOrdinal, CfgPointId, ByteSpan)>,
    pub(super) widened_borrowed_extent_calls: Vec<(CfgPointId, OccurrenceOrdinal, ByteSpan)>,
    array_conditional_forwarded: bool,
    pub(super) array_calls: BTreeMap<CfgPointId, (OccurrenceOrdinal, CfgPointId, ReferenceBindingId)>,
    pub(super) array_returns: BTreeSet<Option<ArrayReturnPath>>,
    pub(super) fresh_recommit_leaf: Option<RecommittedArrayExtent>,
    pub(super) array_rebinds: BTreeMap<CfgPointId, (CfgPointId, ReferenceBindingId, OccurrenceOrdinal)>,
    pub(super) local_array_failure_arms: BTreeMap<usize, Option<CfgPointId>>,
    retained_array_null_endpoints: HashMap<BlockOrdinal, CfgPointId>,
    pub(super) allocation_slots: BTreeMap<CfgPointId, (usize, usize)>,
    pub(super) calls: BTreeMap<CfgPointId, OccurrenceOrdinal>,
    pub(super) mixed_result_calls: BTreeSet<CfgPointId>,
    multi_disqualifying_effect: bool,
    pub(super) sealed_multi_forward: Option<(CfgPointId, Vec<usize>)>,
    pub(super) sealed_multi_result: Option<Vec<((usize, usize), usize)>>,
    pub(super) multi_selected_calls: BTreeMap<CfgPointId, (OccurrenceOrdinal, usize)>,
    pub(super) multi_result_calls: BTreeSet<CfgPointId>,
    pub(super) multi_result_bindings: BTreeMap<CfgPointId, Vec<ReferenceBindingId>>,
    pub(super) mixed_result_bindings: BTreeSet<CfgPointId>,
    pub(super) mixed_forward: Option<CfgPointId>,
    pub(super) mixed_arm_backings: [MixedArmBacking; 2],
    mixed_branch_return: Option<Box<MixedBranchReturn>>,
    pub(super) returns: BTreeMap<CfgPointId, BTreeSet<Option<OwnerSource>>>,
    endpoints: BTreeMap<(CfgPointId, usize), ScopeEndpoint>,
    pub(super) unsupported: BTreeSet<CfgPointId>,
    unproved_receipt_loans: BTreeMap<CfgPointId, CfgPointId>,
    abandoned_temporaries: BTreeMap<CfgPointId, CfgPointId>,
    crossed_temporary_calls: BTreeMap<CfgPointId, BTreeSet<CfgPointId>>,
    pub(super) returning_leaf: bool,
    pub(super) checked_result_origins: BTreeSet<ReferenceOriginId>,
    pub(super) independent_checked_result: bool,
    pub(super) raw_read_forward_candidate: Option<CfgPointId>,
    pub(super) raw_read_forward_contract: bool,
    pub(super) raw_read_forward_result: bool,
    pub(super) formals: BTreeMap<usize, ReferenceBindingId>,
    pub(super) formal_unsupported: BTreeSet<usize>,
    pub(super) formal_forward: Option<(usize, CfgPointId, usize, usize)>,
    multi_formal_forward: BTreeMap<(CfgPointId, usize, usize), usize>,
    conditional_formal_forwards: BTreeSet<(usize, CfgPointId, usize, usize, CfgPointId)>,
    conditional_formal_inputs: HashMap<(CfgPointId, usize, usize), usize>,
    pub(super) checked_successor_candidate: Option<CfgPointId>,
    pub(super) checked_successor_contract: bool,
    pub(super) checked_successor_result: bool,
    raw_invalid: Option<CfgPointId>,
    pub(super) read_formals: BTreeSet<usize>,
    pub(super) read_formal_fields: BTreeMap<usize, ScalarStructFieldId>,
    read_invalid: BTreeMap<ReadSource, CfgPointId>,
    read_loads: BTreeSet<ReadSource>,
    read_active: BTreeSet<ReadSource>,
    read_edges: BTreeMap<ReadSource, BTreeSet<(CfgPointId, usize)>>,
    raw_terminals: BTreeSet<(CfgPointId, Vec<usize>)>,
    raw_uses: BTreeSet<(CfgPointId, usize, Vec<usize>)>,
    pub(super) inputs: BTreeMap<(CfgPointId, usize, usize, ArgumentProvenance), BTreeSet<Option<InputOrigin>>>,

}

impl AggregateFlowResult {
    #[cfg(test)]
    pub(super) fn mixed_branch_return_locations(
        &self,
    ) -> Option<(OccurrenceOrdinal, [CfgPointId; 2], [BlockPosition; 2])> {
        let plan = self.mixed_branch_return.as_ref()?;
        Some((plan.shape.conditional, plan.shape.outputs, plan.allocations))
    }

    pub(super) fn can_seal_selected_mixed(&self) -> bool {
        self.calls.len() >= 3 && self.mixed_result_calls.is_empty()
            && self.unsupported.is_empty() && self.unproved_receipt_loans.is_empty()
    }

    pub(super) fn install_selected_mixed(&mut self, choice: LocalReceiptChoice) {
        assert!(self.selected_mixed.replace(choice).is_none(), "duplicate exact mixed owner proof");
    }

    pub(super) fn sealed_mixed_owner(
        &self, cfg: &ScalarReferenceCfg, lanes: MixedOwnerResultLanes,
    ) -> Option<SealedMixedOwner> {
        if let Some(choice) = &self.selected_mixed {
            if let LocalChoiceUse::MixedReturn { call, outputs, lanes: sealed } = choice.use_site {
                return (lanes == sealed).then_some(SealedMixedOwner::Selected { lanes, call: call.0, outputs: outputs.map(|output| output.0) });
            }
        }
        if !self.unsupported.is_empty() { return None; }
        if let Some(branch) = &self.mixed_branch_return {
            return (branch.shape.owner_lane == lanes.owner).then_some(SealedMixedOwner::Branches { lanes });
        }
        let mut owners = self.return_owners(cfg, Some(lanes.owner));
        let Some(Some(owner @ OwnerSource::Allocation(point))) = owners.next() else { return None };
        if !owners.all(|current| current == Some(owner)) { return None; }
        let &(block, item) = self.allocation_slots.get(&point)?;
        Some(SealedMixedOwner::Allocation { lanes, block, item })
    }

    fn has_local_multi_allocation_census(&self, width: usize) -> bool {
        !self.multi_disqualifying_effect && self.unsupported.is_empty()
            && self.returns.len() == width && self.allocation_slots.len() == width
            && self.calls.is_empty() && self.multi_result_calls.is_empty()
    }

    pub(super) fn multi_local_result(&self, cfg: &ScalarReferenceCfg, sites: &FunctionCallSites)
        -> Option<Vec<((usize, usize), usize)>>
    {
        let outputs = &sites.boundary.root_outputs;
        if outputs.len() < 2 || !outputs.iter().all(|slot| matches!(slot.ty, ScalarType::Struct(_)))
            || !sites.boundary.parameters.iter().all(|parameter| ordinary_value(&parameter.ty))
            || !self.has_local_multi_allocation_census(outputs.len())
        { return None; }
        let occurrences = sites.structure.blocks.get(sites.structure.root.0)?.final_outputs();
        let mut seen = BTreeSet::new();
        let mut lanes = Vec::with_capacity(outputs.len());
        for ((&returned, origins), authored) in self.returns.iter().zip(occurrences) {
            let CfgPointKind::ReturnOutput { output, value_point, checked: false } = cfg.initial_points.get(returned.0)?.kind
                else { return None };
            if output != lanes.len() || authored.output != output || origins.len() != 1 { return None; }
            let OwnerSource::Allocation(original) = origins.first().copied().flatten()? else { return None };
            if !seen.insert(original) { return None; }
            let &(block, item) = self.allocation_slots.get(&original)?;
            let Some(PlainNameIdentity::Lexical(binding)) = sites.prepared_plain_name(authored.expression) else { return None };
            let read = cfg.initial_points.get(value_point.0)?;
            let moved = cfg.initial_points.get(linear_successor(&cfg.initial_points, value_point)?.0)?;
            if block != sites.structure.root.0
                || !matches!(&read.kind, CfgPointKind::Read { binding: observed } if observed == binding)
                || !matches!(&moved.kind, CfgPointKind::Move { owner, place, ty }
                    if owner == binding && &place.binding == binding && place.projections.is_empty() && ty == &outputs[output].ty)
            { return None; }
            if lanes.last().is_some_and(|&(_, previous)| previous >= authored.expression.0) {
                return None;
            }
            lanes.push(((block, item), authored.expression.0));
        }
        (lanes.len() == outputs.len()).then_some(lanes)
    }

    pub(super) fn multi_forward_result(&self, cfg: &ScalarReferenceCfg, sites: &FunctionCallSites)
        -> Option<(CfgPointId, Vec<usize>)>
    {
        let (&call, &(_, width)) = self.multi_selected_calls.first_key_value()?;
        let receivers = self.multi_result_bindings.get(&call)?;
        let outputs = &sites.boundary.root_outputs;
        if self.multi_selected_calls.len() != 1 || self.multi_result_calls.len() != 1
            || width != receivers.len() || width != outputs.len() || width != self.returns.len()
            || !self.allocation_slots.is_empty() || !self.calls.is_empty() || !self.unsupported.is_empty()
            || self.multi_disqualifying_effect
        { return None; }
        let roots = sites.structure.blocks.get(sites.structure.root.0)?.final_outputs();
        let mut expressions = Vec::with_capacity(width);
        for ((&point, origins), authored) in self.returns.iter().zip(roots) {
            let lane = expressions.len();
            let expected = receivers.get(lane)?;
            let CfgPointKind::ReturnOutput { output, value_point, checked: false } = cfg.initial_points.get(point.0)?.kind
                else { return None };
            let read = cfg.initial_points.get(value_point.0)?;
            let moved = cfg.initial_points.get(linear_successor(&cfg.initial_points, value_point)?.0)?;
            if output != lane || authored.output != lane
                || !origins.iter().copied().eq([Some(OwnerSource::CallOutput(call, lane))])
                || !matches!(&read.kind, CfgPointKind::Read { binding } if binding == expected)
                || !matches!(&moved.kind, CfgPointKind::Move { owner, place, ty }
                    if owner == expected && &place.binding == expected && place.projections.is_empty() && ty == &outputs[lane].ty)
            { return None; }
            if expressions.last().is_some_and(|&previous| previous >= authored.expression.0) {
                return None;
            }
            expressions.push(authored.expression.0);
        }
        (expressions.len() == width).then_some((call, expressions))
    }

    fn return_owners<'a>(&'a self, cfg: &'a ScalarReferenceCfg, owner_lane: Option<usize>)
        -> impl Iterator<Item = Option<OwnerSource>> + 'a
    {
        self.returns.iter().filter(move |(point, _)| owner_lane.is_none_or(|owner| matches!(cfg.points[point.0].kind,
            CfgPointKind::ReturnOutput { output, .. } if output == owner)))
            .flat_map(|(_, alternatives)| alternatives.iter().copied())
    }

    fn reject_receipt_loan(&mut self, point: CfgPointId, value: Option<&Value>) -> bool {
        if let Some(Value::ReceiptLoan { call, .. }) = value {
            self.unproved_receipt_loans.entry(*call).or_insert(point);
            true
        } else {
            false
        }
    }

    fn owner_endpoints(&self, owner: OwnerSource) -> impl Iterator<Item = ((CfgPointId, usize), bool)> + '_ {
        self.endpoints.iter().filter_map(move |(&endpoint, receipts)| {
            receipts.receipt(owner).map(|always| (endpoint, always))
        })
    }

    fn invalidate_raw(&mut self, point: CfgPointId) {
        self.raw_invalid = Some(self.raw_invalid.map_or(point, |previous| previous.min(point)));
    }

    fn account_raw(&mut self, point: CfgPointId, value: Option<&Value>) {
        if let Some(source) = value.and_then(|value| value.read_source()) {
            self.read_invalid.entry(source).or_insert(point);
        }
        match value {
            Some(Value::View(OwnerSource::CallOutput(..)) |
                Value::Aggregate { backing: OwnerSource::CallOutput(..), .. }) => {
                self.unsupported.insert(point);
            }
            Some(Value::RawFormal(_) | Value::RawCell { owner: None, .. }) => {
                self.invalidate_raw(point);
            }
            Some(Value::RawCell { owner: Some(slot), .. } | Value::View(OwnerSource::Formal(slot)) |
                Value::Aggregate { backing: OwnerSource::Formal(slot), .. }) => {
                self.formal_unsupported.insert(*slot);
            }
            _ => {}
        }
    }

    fn proved_literal_array_route_ref(&self) -> Option<&LiteralArrayRoute> {
        let route = self.literal_array_route.as_ref()?;
        let complete = match route {
            LiteralArrayRoute::Replacement { unit: Some(unit), .. } =>
                self.literal_array_join.complete(unit.other_write.is_some()),
            _ => true,
        };
        (!self.literal_array_unknown && complete).then_some(route)
    }

    fn proved_literal_array_route(&self) -> Option<LiteralArrayRoute> {
        self.proved_literal_array_route_ref().copied()
    }

    fn proved_literal_array_caller(&self, key: BodyKey, is_monomorphic: bool) -> Option<&LiteralArrayRoute> {
        if !is_monomorphic || key.2.is_some() {
            return None;
        }
        self.proved_literal_array_route_ref().filter(|route| matches!(route, LiteralArrayRoute::Replacement { .. }))
    }

    pub(super) fn has_observations(&self) -> bool {
        !self.fallible_call_initializers.is_empty() || !self.fallible_call_expressions.is_empty() || !self.guarded_array_returns.is_empty() || !self.widened_fixed_copies.is_empty() || !self.widened_owning_receives.is_empty() || self.widened_literal_factory.is_some() || !self.widened_join_receivers.is_empty() || !self.widened_join_replacements.is_empty() || !self.widened_rebinds.is_empty() || self.borrowed_extent_observer.is_some() || self.borrowed_extent_call.is_some() || !self.widened_borrowed_extent_calls.is_empty() || self.borrowed_extent_forward.is_some()
            || self.array_formal_extent_required || self.literal_array_index_required.is_some() || self.literal_array_extent_required.is_some() || self.proved_literal_array_route_ref().is_some()
            || (self.checked_producer_authoritative && !self.checked_producer_backing.is_empty())
            || self.checked_backing_assignment.is_some() || self.checked_backing_forward.is_some()
            || self.scalar_descriptor_assignment.is_some() || self.fresh_recommit_leaf.is_some() || !self.array_returns.is_empty() || !self.array_rebinds.is_empty()
            || self.returning_leaf || !self.calls.is_empty() || !self.mixed_result_calls.is_empty() || !self.multi_result_calls.is_empty() || !self.returns.is_empty() || !self.formals.is_empty() || !self.inputs.is_empty() || !self.raw_terminals.is_empty() || !self.read_formals.is_empty()
    }
}

pub(super) fn returning_leaf_point(kind: &CfgPointKind) -> bool {
    match kind {
        CfgPointKind::Entry
        | CfgPointKind::ScopeEnter
        | CfgPointKind::ScopeExit
        | CfgPointKind::Read { .. }
        | CfgPointKind::ReturnOutput { checked: false, .. }
        | CfgPointKind::Return => true,
        CfgPointKind::Assign { target, .. } => target.projections.is_empty(),
        CfgPointKind::Evaluate(expression) => matches!(expression,
            ScalarExpression::Integer { .. } | ScalarExpression::Float { .. }
            | ScalarExpression::Boolean { .. } | ScalarExpression::Char { .. }
            | ScalarExpression::Name { .. } | ScalarExpression::Binary {
                operator: BinaryOperator::Add | BinaryOperator::Subtract | BinaryOperator::Multiply,
                ..
            }),
        _ => false,
    }
}

impl AggregateFlowFacts {
    pub(super) fn value_deadlines<'a>(&self, ordinary_last_use: &'a [usize]) -> std::borrow::Cow<'a, [usize]> {
        let mut deadlines = std::borrow::Cow::Borrowed(ordinary_last_use);
        let mut record = |producer: CfgPointId, consumer: CfgPointId| {
            if deadlines[producer.0] < consumer.0 {
                deadlines.to_mut()[producer.0] = consumer.0;
            }
        };
        for (&consumer, inputs) in self.opaque_container_inputs.iter().chain(&self.receipt_loan_sinks) {
            for &producer in inputs {
                record(producer, consumer);
            }
        }
        for (&consumer, inputs) in &self.literals {
            for &(_, producer) in inputs {
                record(producer, consumer);
            }
        }
        for (&consumer, &(producer, _)) in &self.installations {
            record(producer, consumer);
        }
        for (&consumer, producers) in &self.receipt_loan_forwarding {
            for &producer in producers {
                record(producer, consumer);
            }
        }
        deadlines
    }

    pub(super) fn entry_state(&self) -> AggregateEdgeState {
        let mut state = AggregateEdgeState {
            array_formal_live: self.array_formal.is_some(),
            local_array: (self.local_array_copy_allocation.is_some()
                && (!self.local_array_failure_arms.is_empty() || !self.checked_producer_arms.is_empty()))
                .then(LocalArrayLife::default),
            ..AggregateEdgeState::default()
        };
        for (&slot, binding) in &self.formals {
            state.bindings.insert(binding.clone(), (
                Some(Value::Aggregate { backing: OwnerSource::Formal(slot), field: None }),
                ReferenceScopeId(0),
                None,
            ));
        }
        for (&slot, binding) in &self.raw_formals {
            state.bindings.insert(binding.clone(), (Some(Value::RawFormal(slot)), ReferenceScopeId(0), None));
        }
        state
    }

    fn exact_multi_initializer(&self, rhs: CfgPointId, call: CfgPointId, lane: usize) -> bool {
        if lane == 0 {
            rhs == call && self.multi_owner_calls.contains_key(&call)
        } else {
            self.multi_owner_projections.get(&rhs) == Some(&(call, lane))
        }
    }

    pub(super) fn tracks_read_sources(&self) -> bool {
        !self.formals.is_empty() || !self.raw_formals.is_empty()
    }

    // During CFG construction the final route is not yet known. Preserve
    // legacy scope metadata even when the private observer never enrolls.
    pub(super) fn needs_scope_exit_metadata(&self) -> bool {
        self.literal_array_bind.is_some() || self.observes_legacy_values()
    }

    fn observes_legacy_values(&self) -> bool {
        self.array_formal.is_some() || !self.array_calls.is_empty()
            || self.mixed_arm_projection.is_some()
            || !self.checked_producer_arms.is_empty() || !self.views.is_empty() || !self.calls.is_empty() || !self.multi_owner_calls.is_empty() || !self.formals.is_empty() || !self.input_moves.is_empty() || !self.raw_formals.is_empty()
    }

    // Select observers after CFG construction; this is only a demand gate,
    // not authority to transfer or release an allocation.
    pub(super) fn observation_mode(&self) -> Option<AggregateObservationMode> {
        let legacy = self.observes_legacy_values();
        let literal = self.literal_array_bind.is_some_and(|allocation|
            self.allocations.len() == 1 && self.allocations.values().next() == Some(&allocation.bind))
            && match (self.literal_array_value, self.literal_array_write, self.literal_array_unit) {
                (Some(_), None, None) => self.literal_array_writer.is_none(),
                (None, Some(_), None) => self.literal_array_writer.is_none(),
                (None, Some(_), Some(_)) => true,
                _ => false,
            };
        (literal || legacy).then_some(AggregateObservationMode { literal, legacy })
    }

    fn visit_literal_array(
        &self,
        point: &ReferenceFlowPoint,
        state: &mut AggregateEdgeState,
        result: &mut AggregateFlowResult,
    ) {
        let Some(allocation) = self.literal_array_bind else { return };
        let Some((binding, &bind)) = self.allocations.first_key_value() else { return };
        if self.allocations.len() != 1 || bind != allocation.bind {
            result.literal_array_unknown = true;
            return;
        }
        let mut completed = None;
        let unit = self.literal_array_unit;
        let root = point.scope == ReferenceScopeId(0);
        let writer_scope = unit.map_or(root, |unit| point.scope == unit.writer_scope);
        use LiteralArrayPhase::*;
        let retained = unit.and_then(|unit| unit.retained);
        let retained_scope = retained.is_some_and(|retained| point.scope == retained.scope);
        let other_write = unit.and_then(|unit| unit.other_write);
        let active_write = match (unit, state.literal_array_writer_arm) {
            (None, None) if root => self.literal_array_write,
            (Some(unit), Some(side)) if side == unit.writer_side && writer_scope =>
                self.literal_array_write,
            (Some(unit), Some(ArrayWriterSide::Else))
                if unit.writer_side == ArrayWriterSide::Then && retained_scope => other_write,
            _ => None,
        };
        let next = if (!root && !writer_scope && !retained_scope)
            || (point.successors.len() > 1 && !unit.is_some_and(|unit| unit.branch == point.id))
        {
            Unknown
        } else {
            match (state.literal_array_phase, &point.kind) {
                (BeforeBind, CfgPointKind::Entry | CfgPointKind::ScopeEnter) => BeforeBind,
                (BeforeBind, CfgPointKind::Evaluate(_)) if point.id == allocation.placeholder => BeforeBind,
                (BeforeBind, CfgPointKind::Evaluate(value))
                    if self.widened_literal_factory && pure_widened_element(value) => BeforeBind,
                (BeforeBind, CfgPointKind::Bind { binding: actual })
                    if point.id == allocation.bind && actual == binding => Original,
                (Original, CfgPointKind::Read { .. }) if root && unit.is_some_and(|unit|
                    unit.operands.is_some_and(|[read, literal]|
                        read == point.id && point.successors.as_slice() == [literal])) => ConditionRead,
                (ConditionRead, CfgPointKind::Evaluate(ScalarExpression::Integer { .. }))
                    if root && unit.is_some_and(|unit| unit.operands.is_some_and(|[_, literal]|
                        literal == point.id && point.successors.as_slice() == [unit.condition])) =>
                    ConditionLiteral,
                (ConditionLiteral, CfgPointKind::Evaluate(ScalarExpression::Binary {
                    operator: BinaryOperator::Equal, .. }))
                    if root && unit.is_some_and(|unit| unit.condition == point.id
                        && point.successors.as_slice() == [unit.branch]) => Condition,
                (Original, CfgPointKind::Evaluate(ScalarExpression::Boolean { .. }) | CfgPointKind::Read { .. })
                    if root && unit.is_some_and(|unit| unit.operands.is_none()
                        && unit.condition == point.id
                        && point.successors.as_slice() == [unit.branch]) => Condition,
                (Condition, CfgPointKind::Branch { .. })
                    if root && unit.is_some_and(|unit| unit.branch == point.id
                        && point.successors.as_slice() == unit.branch_successors()) =>
                    Forked(point.id),
                (Forked(branch), CfgPointKind::ScopeEnter)
                    if unit.is_some_and(|unit| unit.branch == branch && unit.writer_entry == point.id
                        && point.scope == unit.writer_scope) =>
                {
                    state.literal_array_writer_arm = unit.map(|unit| unit.writer_side);
                    WriterOriginal
                }
                (Forked(branch), CfgPointKind::ScopeEnter)
                    if unit.is_some_and(|unit| unit.branch == branch)
                        && other_write.is_some()
                        && retained.is_some_and(|other| other.entry == point.id && retained_scope) =>
                {
                    state.literal_array_writer_arm = Some(ArrayWriterSide::Else);
                    WriterOriginal
                }
                (Forked(branch), CfgPointKind::ScopeEnter)
                    if unit.is_some_and(|unit| unit.branch == branch)
                        && other_write.is_none()
                        && retained.is_some_and(|retained| retained.entry == point.id
                            && retained_scope && point.successors.as_slice() == [retained.exit]) =>
                    RetainedOriginal,
                (RetainedOriginal, CfgPointKind::ScopeExit)
                    if retained.is_some_and(|retained| retained.exit == point.id && retained_scope)
                        && unit.is_some_and(|unit| point.successors.as_slice() == [unit.join]) =>
                    RetainedExit(point.id),
                (Replaced, CfgPointKind::ScopeExit)
                    if writer_scope && unit.is_some_and(|unit| unit.writer_exit == point.id
                        && state.literal_array_writer_arm == Some(unit.writer_side)
                        && point.successors.as_slice() == [unit.join]) => WriterExit(point.id),
                (Replaced, CfgPointKind::ScopeExit)
                    if other_write.is_some() && retained_scope
                        && state.literal_array_writer_arm == Some(ArrayWriterSide::Else)
                        && retained.is_some_and(|other| other.exit == point.id)
                        && unit.is_some_and(|unit| point.successors.as_slice() == [unit.join]) =>
                    WriterExit(point.id),
                (source @ (Forked(_) | WriterExit(_) | RetainedExit(_)), CfgPointKind::Join) if root =>
                    unit.map_or(Unknown, |unit| unit.arrive_at_join(point.id, source)),
                (Original, CfgPointKind::Read { binding: actual }) if actual == binding
                    && unit.is_none() && self.literal_array_write.is_none() => Read(point.id),
                (Read(value), CfgPointKind::Move { place, owner, ty: ScalarType::RuntimeArray { .. } })
                    if owner == binding && &place.binding == binding && place.projections.is_empty() => Moved(value),
                (Moved(value), CfgPointKind::ReturnOutput { output: 0, value_point, checked: false })
                    if value == *value_point =>
                {
                    match self.literal_array_value {
                        Some((recorded, output)) if recorded == value => Output(output),
                        _ => Unknown,
                    }
                }
                (Output(output), CfgPointKind::ScopeExit) => ProducerExit(output),
                (ProducerExit(output), CfgPointKind::Return) if point.successors.is_empty() => {
                    completed = Some(LiteralArrayRoute::FreshLeaf { allocation, output });
                    Finished
                }
                (Original | WriterOriginal, CfgPointKind::Read { .. })
                    if active_write.is_some_and(|write| write.argument.is_some_and(|argument| argument.read == point.id)) =>
                    ArgumentRead(point.id),
                (phase @ (Original | WriterOriginal | ArgumentRead(_)), CfgPointKind::Call { output: 0,
                    target: ResolvedCallTarget::ModuleCallable {
                        concrete: ConcreteCallSelection::Declaration, ..
                    }, argument_points, .. })
                    if active_write.is_some_and(|write| write.rhs == point.id
                        && match (phase, write.argument.map(|argument| argument.read), argument_points.as_slice()) {
                            (Original | WriterOriginal, None, []) => true,
                            (ArgumentRead(seen), Some(expected), [actual]) => seen == expected && seen == *actual,
                            _ => false,
                        }) => Call(point.id),
                (Call(call), CfgPointKind::Assign { target, rhs_point, .. })
                    if call == *rhs_point && &target.binding == binding && target.projections.is_empty()
                        && active_write.is_some_and(|write|
                            write.rhs == *rhs_point && write.writer == point.id) => Replaced,
                (phase @ (Replaced | JoinedOriginal | JoinedFresh | JoinedOtherFresh | IndexSelector(_)),
                    CfgPointKind::Evaluate(_) | CfgPointKind::Read { .. })
                    if root && self.literal_array_index_output.is_some_and(|index|
                        point.id < index.read
                            && match phase {
                                Replaced => unit.is_none() && point.id == index.first,
                                JoinedOriginal | JoinedFresh | JoinedOtherFresh =>
                                    unit.is_some() && point.id == index.first,
                                IndexSelector(expected) => point.id == expected,
                                _ => false,
                            }
                            && point.successors.as_slice() == [CfgPointId(point.id.0 + 1)]) =>
                {
                    // Complete outgoing coverage remains mandatory. A later
                    // bad read/return still marks the entire route unknown.
                    result.literal_array_join.observe_exit(phase);
                    IndexSelector(CfgPointId(point.id.0 + 1))
                }
                (IndexSelector(expected), CfgPointKind::ReadPlace { place: ScalarPlace::Index { base, .. },
                    pointer_point: None, candidates, reads_origin: false })
                    if point.id == expected && self.literal_array_index_output.is_some_and(|index| point.id == index.read)
                        && matches!(base.as_ref(), ScalarPlace::Name { .. })
                        && matches!(candidates.as_slice(), [place] if &place.binding == binding
                            && matches!(place.projections.as_slice(), [ReferencePlaceProjection::Index(_)])) =>
                    ExtentValue(point.id),
                (Replaced, CfgPointKind::Borrow { place, loan })
                    if root && unit.is_none() && &place.binding == binding && place.projections.is_empty()
                        && loan.mode == ScalarReferenceMutability::Shared
                        && self.literal_array_extent_output.is_some_and(|(call, _)| point.successors.as_slice() == [call]) =>
                    ExtentBorrow(point.id),
                (ExtentBorrow(borrow), CfgPointKind::Call { output: 0,
                    target: ResolvedCallTarget::Core(CoreOperationId::ArrayLen), argument_points, .. })
                    if argument_points.as_slice() == [borrow]
                        && self.literal_array_extent_output.is_some_and(|(call, _)| point.id == call) =>
                    ExtentValue(point.id),
                (ExtentValue(call), CfgPointKind::ReturnOutput { output: 0, value_point, checked: false })
                    if *value_point == call => ExtentOutput,
                (ExtentOutput, CfgPointKind::ScopeExit) if root => ExtentExit(point.id),
                (ExtentExit(exit), CfgPointKind::Return) if point.successors.is_empty() => {
                    if let (Some(write), Some(&block)) =
                        (self.literal_array_write, self.scope_exits.get(&exit))
                    {
                        completed = Some(LiteralArrayRoute::Replacement { original: allocation,
                            write, exit, block, unit });
                        Finished
                    } else {
                        Unknown
                    }
                }
                (phase @ (Replaced | JoinedOriginal | JoinedFresh | JoinedOtherFresh), CfgPointKind::ScopeExit)
                    if root && point.successors.is_empty()
                        && (unit.is_none() == (phase == Replaced)) =>
                {
                    if let (Some(write), Some(&block)) =
                        (self.literal_array_write, self.scope_exits.get(&point.id))
                    {
                        completed = Some(LiteralArrayRoute::Replacement { original: allocation,
                            write, exit: point.id, block, unit });
                        result.literal_array_join.observe_exit(phase);
                        Finished
                    } else {
                        Unknown
                    }
                }
                _ => Unknown,
            }
        };
        if next == Unknown || point.successors.is_empty() && next != Finished {
            result.literal_array_unknown = true;
        }
        if let Some(completed) = completed {
            if result.literal_array_route.replace(completed).is_some_and(|old| old != completed) {
                result.literal_array_unknown = true;
            }
        }
        state.literal_array_phase = next;
    }

    pub(super) fn visit(
        &self,
        mode: AggregateObservationMode,
        point: &ReferenceFlowPoint,
        points: &[ReferenceFlowPoint],
        state: &mut AggregateEdgeState,
        result: &mut AggregateFlowResult,
        sites: &FunctionCallSites,
        value_deadlines: Option<&[usize]>,
    ) {
        if mode.literal {
            self.visit_literal_array(point, state, result);
        }
        if !mode.legacy {
            return;
        }
        let id = point.id;
        if let Some(local) = &mut state.local_array {
            let (binding, &allocation) = self.allocations.first_key_value().expect("local array demand");
            if id == allocation {
                local.invalid |= local.live || local.pending.is_some() || point.scope != ReferenceScopeId(0);
                local.live = true;
            }
            let view = self.views.get(&id) == Some(&allocation);
            if view {
                if self.checked_producer_arms.is_empty() {
                    local.invalid = true;
                } else {
                    local.checked_producer_conflict |= local.viewed;
                    local.viewed = true;
                }
            }
            let selected_recommit = |call| {
                self.array_calls.get(&call).is_some_and(|(_, moved, actual)| {
                    actual == binding && Some(*moved) == local.pending && !local.viewed
                })
            };
            if !self.checked_producer_arms.is_empty() {
                local.checked_producer_conflict |= self.checked_producer_nonlocal_installs.contains(&id);
                local.checked_producer_conflict |= match &point.kind {
                    CfgPointKind::Call { output: 0, target: ResolvedCallTarget::Core(CoreOperationId::IntExtend), .. } => false,
                    CfgPointKind::Call { output: 0, .. } => !self.neutral_array_calls.contains(&id) || !selected_recommit(id),
                    CfgPointKind::Call { .. } => !self.neutral_array_projections.get(&id)
                        .is_some_and(|&primary| selected_recommit(primary)),
                    CfgPointKind::AssignThrough { .. }
                    | CfgPointKind::MoveThrough { .. } | CfgPointKind::DeferredMoveThrough { .. }
                    | CfgPointKind::Invalidate { .. } | CfgPointKind::Release { .. }
                    | CfgPointKind::Evaluate(ScalarExpression::ArrayLiteral { .. }) => true,
                    CfgPointKind::Assign { target, rhs_point, .. } => {
                        !target.projections.is_empty()
                            || if &target.binding == binding {
                                !self.array_installs.contains_key(&id) || !selected_recommit(*rhs_point)
                            } else if self.neutral_array_scalars.contains(&target.binding) {
                                false
                            } else {
                                !state.bindings.contains_key(&target.binding)
                                    || self.views.get(rhs_point) != Some(&allocation)
                                    || state.values.get(rhs_point) != Some(&Value::View(OwnerSource::Allocation(allocation)))
                            }
                    }
                    CfgPointKind::Bind { .. } => self.installations.get(&id).is_some_and(|(rhs, _)| {
                        state.values.get(rhs) == Some(&Value::View(OwnerSource::Allocation(allocation)))
                    }),
                    CfgPointKind::Move { place, owner, .. } | CfgPointKind::DeferredMove { place, owner, .. } => {
                        self.checked_producer_arms.iter().any(|(_, terminal)| matches!(terminal,
                            CheckedProducerTerminal::Fresh { descriptor, .. }
                                if descriptor == owner || *descriptor == place.binding))
                    }
                    CfgPointKind::Evaluate(ScalarExpression::RawAddress { .. }) => !view,
                    _ => false,
                };
            }
            match &point.kind {
                CfgPointKind::Borrow { place, .. } if &place.binding == binding => local.invalid = true,
                CfgPointKind::Move { place, owner, .. } if owner == binding => {
                    if local.live && local.pending.is_none() && place.projections.is_empty() && &place.binding == binding {
                        local.live = false;
                        local.pending = Some(id);
                    } else {
                        local.invalid = true;
                    }
                }
                CfgPointKind::DeferredMove { owner, .. } if owner == binding => local.invalid = true,
                CfgPointKind::MoveThrough { .. } | CfgPointKind::DeferredMoveThrough { .. }
                | CfgPointKind::Invalidate { .. } | CfgPointKind::Release { .. } => local.invalid = true,
                CfgPointKind::Call { output: 0, .. } if local.pending.is_some() => {
                    if !self.array_calls.get(&id).is_some_and(|(_, moved, actual)| actual == binding && Some(*moved) == local.pending) {
                        local.invalid = true;
                    }
                }
                CfgPointKind::Assign { target, rhs_point, .. } if &target.binding == binding && target.projections.is_empty() => {
                    if self.array_installs.contains_key(&id) && self.array_calls.get(rhs_point)
                        .is_some_and(|(_, moved, actual)| actual == binding && Some(*moved) == local.pending)
                    {
                        local.pending = None;
                        local.live = true;
                        local.has_rebind = true;
                    } else {
                        local.invalid = true;
                    }
                }
                _ => {}
            }
            if let Some(&arm) = self.local_array_failure_arms.get(&id) {
                result.retained_array_null_endpoints.insert(arm, id);
                let witness = (local.live && !local.invalid && !local.viewed
                    && local.pending.is_none() && local.has_rebind)
                    .then_some(allocation);
                result.local_array_failure_arms
                    .entry(arm.0)
                    .and_modify(|known| {
                        if *known != witness {
                            *known = None;
                        }
                    })
                    .or_insert(witness);
            }
            if let Some((_, CheckedProducerTerminal::Fresh { descriptor, .. })) = self.checked_producer_arms.iter().find(
                |(_, terminal)| matches!(terminal, CheckedProducerTerminal::Fresh { borrow, .. } if *borrow == id),
            ) {
                let backing = match state.bindings.get(descriptor).and_then(|(value, _, _)| *value) {
                    Some(Value::Aggregate { backing: OwnerSource::Allocation(base), field: Some(_) })
                        if local.live && local.viewed && base == allocation =>
                        CheckedProducerBacking::FreshWithAllocation(base),
                    Some(Value::Plain(origin)) if !local.viewed && self.checked_backing_free_literals.contains(&origin) =>
                        CheckedProducerBacking::FreshWithoutBacking,
                    Some(Value::CheckedNullDescriptor) if local.live && !local.viewed =>
                        CheckedProducerBacking::FreshWithExplicitNullAndLiveAllocation(allocation),
                    _ => CheckedProducerBacking::Unknown,
                };
                if local.checked_borrow.replace((id, backing)).is_some() {
                    local.checked_producer_conflict = true;
                }
            }
            if let Some((_, terminal)) = self.checked_producer_arms.iter().find(|(end, _)| *end == id) {
                let backing = if local.invalid || local.checked_producer_conflict || local.pending.is_some() {
                    CheckedProducerBacking::Unknown
                } else {
                    match terminal {
                        CheckedProducerTerminal::Null(_) if !local.viewed => CheckedProducerBacking::NoDescriptor,
                        CheckedProducerTerminal::Fresh { borrow, .. } => {
                            match local.checked_borrow {
                                Some((source, backing)) if source == *borrow => backing,
                                _ => CheckedProducerBacking::Unknown,
                            }
                        }
                        _ => CheckedProducerBacking::Unknown,
                    }
                };
                result.checked_producer_backing.entry(id)
                    .and_modify(|known| {
                        use CheckedProducerBacking::*;
                        *known = match (*known, backing) {
                            (left, right) if left == right => left,
                            (FreshWithAllocation(a) | FreshWithNullableAllocation(a), FreshWithExplicitNullAndLiveAllocation(b))
                            | (FreshWithExplicitNullAndLiveAllocation(a) | FreshWithNullableAllocation(a), FreshWithAllocation(b))
                            | (FreshWithAllocation(a) | FreshWithExplicitNullAndLiveAllocation(a), FreshWithNullableAllocation(b))
                                if a == b => FreshWithNullableAllocation(a),
                            _ => Unknown,
                        };
                    })
                    .or_insert(backing);
            }
        }
        if let (CfgPointKind::Assign { target, rhs_point, .. }, Some(&destination)) =
            (&point.kind, self.array_installs.get(&id))
        {
            if target.projections.is_empty() && self.array_calls.get(rhs_point)
                .is_some_and(|(_, _, binding)| *binding == target.binding)
            {
                result.array_rebinds.insert(id, (*rhs_point, target.binding.clone(), destination));
            }
        }
        if let Some(formal) = &self.array_formal {
            if let Some(conditional) = &self.conditional_array_return {
                if let Some(arm) = conditional.arms.iter().find(|arm| arm.exit == id) {
                    let verified = state.array_formal_pending == Some(arm.moved);
                    state.array_conditional_output = verified.then_some(id);
                    state.array_tail_dependency = arm.tail_call.filter(|_| verified);
                    if let Some(call) = state.array_tail_dependency {
                        // A tail call consumes a proof obligation, not a grounding path.
                        state.array_dependencies.insert(call);
                    }
                } else if id == conditional.join {
                    state.array_conditional_output = conditional.arms.iter()
                        .any(|arm| state.array_conditional_output == Some(arm.exit)
                            && state.array_formal_pending == Some(arm.moved)
                            && state.array_tail_dependency == arm.tail_call)
                        .then_some(id);
                }
            }
            if result.array_neutral || result.array_extent_flow_safe {
                let compatible = match &point.kind {
                    CfgPointKind::Entry | CfgPointKind::ScopeEnter | CfgPointKind::ScopeExit
                    | CfgPointKind::Read { .. } | CfgPointKind::Branch { .. } | CfgPointKind::Join
                    | CfgPointKind::ReturnOutput { checked: false, .. } | CfgPointKind::Return
                    | CfgPointKind::ConditionalOutput { .. } => true,
                    CfgPointKind::Bind { binding } => self.neutral_array_scalars.contains(binding),
                    CfgPointKind::CaptureAssignmentPrevious { .. } => true,
                    CfgPointKind::ReadPlace { pointer_point: None, candidates, reads_origin: false, .. } =>
                        state.array_formal_live && matches!(candidates.as_slice(), [place]
                            if &place.binding == formal && matches!(place.projections.as_slice(), [ReferencePlaceProjection::Index(_)])),
                    CfgPointKind::Assign { target, rhs_point, .. } => target.projections.is_empty()
                        && (self.neutral_array_scalars.contains(&target.binding)
                            || (&target.binding == formal && self.array_installs.contains_key(&id)
                                && self.neutral_array_calls.contains(rhs_point))),
                    CfgPointKind::Call { output: 0, target: ResolvedCallTarget::Core(CoreOperationId::IntExtend), .. } => true,
                    CfgPointKind::Call { output: 0, .. } => self.neutral_array_calls.contains(&id)
                        && self.array_calls.get(&id).is_some_and(|(_, moved, binding)|
                            binding == formal && Some(*moved) == state.array_formal_pending),
                    CfgPointKind::Call { .. } => self.neutral_array_projections.get(&id)
                        .and_then(|primary| self.array_calls.get(primary))
                        .is_some_and(|(_, moved, binding)| binding == formal && Some(*moved) == state.array_formal_pending),
                    CfgPointKind::Move { place, owner, ty } => &place.binding == owner
                        && place.projections.is_empty()
                        && (owner == formal
                            || matches!(ty, ScalarType::Enum(_)) && self.neutral_array_scalars.contains(owner)),
                    CfgPointKind::Evaluate(value) => neutral_scalar_evaluation(value),
                    _ => false,
                };
                result.array_neutral &= compatible;
                result.array_extent_flow_safe &= compatible || self.array_independent_scalar_effects.contains(&id);
            }
            // Conditional authority is limited to the existing effect-neutral
            // fragment; an unresolved alias, release or backing effect is unknown.
            if self.conditional_array_return.is_some() && !result.array_neutral {
                result.array_invalid = true;
            }
            match &point.kind {
                CfgPointKind::Borrow { place, .. } if &place.binding == formal => {
                    result.array_invalid |= !self.array_formal_extent_borrows.contains(&id);
                }
                CfgPointKind::Move { place, owner, .. } if owner == formal => {
                    if state.array_formal_live && place.projections.is_empty() && &place.binding == formal {
                        state.array_formal_live = false;
                        state.array_formal_pending = Some(id);
                    } else {
                        result.array_invalid = true;
                    }
                }
                CfgPointKind::Assign { target, rhs_point, .. }
                    if &target.binding == formal && target.projections.is_empty() =>
                {
                    if self.array_installs.contains_key(&id) && self.array_calls.get(rhs_point)
                        .is_some_and(|(_, moved, binding)| binding == formal && Some(*moved) == state.array_formal_pending)
                    {
                        state.array_formal_pending = None;
                        state.array_formal_live = true;
                        state.array_dependencies.insert(*rhs_point);
                        state.array_last_recommit = Some(*rhs_point);
                    } else {
                        result.array_invalid = true;
                    }
                }
                CfgPointKind::ReturnOutput { output: 0, value_point, .. } => {
                    let conditional = state.array_conditional_output == Some(*value_point);
                    result.array_conditional_forwarded |= conditional;
                    state.array_return_forwarded = conditional
                        || self.array_return.is_some_and(|(value, moved)|
                            value == *value_point && Some(moved) == state.array_formal_pending);
                }
                CfgPointKind::Return => {
                    // Every normal return must have carried the checked formal to lane zero.
                    // The pending formal move alone says nothing about a different output.
                    result.array_returns.insert(
                        state.array_return_forwarded.then(|| ArrayReturnPath {
                            dependencies: state.array_dependencies.clone(),
                            tail_call: state.array_tail_dependency,
                            last_producer: state.array_tail_dependency.or(state.array_last_recommit),
                        })
                    );
                }
                _ => {}
            }
        }
        if !state.pending_temporaries.is_empty() {
            match &point.kind {
                CfgPointKind::Call {
                    output: 0,
                    target: ResolvedCallTarget::Core(CoreOperationId::SystemPanic)
                        | ResolvedCallTarget::ExternCallable { .. }
                        | ResolvedCallTarget::LocalCallable(_)
                        | ResolvedCallTarget::CallableField { .. },
                    ..
                } | CfgPointKind::Return => {
                    for producer in state.pending_temporaries.keys() {
                        result.abandoned_temporaries.entry(*producer).or_insert(id);
                    }
                }
                CfgPointKind::ScopeExit => {
                    state.pending_temporaries.retain(|producer, scope| {
                        if *scope != point.scope { return true }
                        result.abandoned_temporaries.entry(*producer).or_insert(id);
                        false
                    });
                }
                _ => {}
            }
        }
        match &point.kind {
            CfgPointKind::ReadPlace { pointer_point: Some(pointer), .. } => {
                let value = state.values.get(pointer);
                if let Some(Value::ReceiptLoan { call, root }) = value {
                    if !self.scalar_receipt_reads.contains(&id) || !state.holds_receipt(points, *call, *root) {
                        result.reject_receipt_loan(id, value);
                    }
                }
                result.account_raw(id, value);
            }
            CfgPointKind::AssignThrough { pointer_point: pointer, .. }
            | CfgPointKind::Invalidate { address_point: pointer, .. }
            | CfgPointKind::Release { target: ReleaseTarget::Checked { address_point: pointer, .. } } => {
                let value = state.values.get(pointer);
                result.reject_receipt_loan(id, value);
                result.account_raw(id, value);
            }
            CfgPointKind::MoveThrough { pointer_point, .. }
            | CfgPointKind::DeferredMoveThrough { pointer_point, .. } => {
                result.reject_receipt_loan(id, state.values.get(pointer_point));
            }
            CfgPointKind::Release { target: ReleaseTarget::Raw { binding } } => {
                result.account_raw(id, state.bindings.get(binding).and_then(|(value, _, _)| value.as_ref()));
            }
            _ => {}
        }
        if let Some(operands) = self.opaque_container_inputs.get(&id) {
            for operand in operands {
                result.account_raw(id, state.values.get(operand));
            }
        }
        if let Some(operands) = self.receipt_loan_sinks.get(&id) {
            for operand in operands {
                result.reject_receipt_loan(id, state.values.get(operand));
            }
        }
        if let Some(binding) = self.receipt_loan_address_sinks.get(&id) {
            result.reject_receipt_loan(id, state.bindings.get(binding).and_then(|(value, _, _)| value.as_ref()));
        }
        if let Some(binding) = self.plain_aliases.get(&id) {
            state.forget_plain(binding);
        }
        let value = if let Some(sources) = self.receipt_loan_forwarding.get(&id) {
            let mut loans = sources.iter().filter_map(|source| match state.values.get(source) {
                Some(loan @ Value::ReceiptLoan { .. }) => Some(*loan),
                _ => None,
            });
            let loan = loans.next();
            for other in loans {
                if Some(other) != loan {
                    result.reject_receipt_loan(id, loan.as_ref());
                    result.reject_receipt_loan(id, Some(&other));
                }
            }
            loan
        } else if let Some((root, whole)) = self.raw_addresses.get(&id) {
            match state.bindings.get(root) {
                Some((Some(Value::Aggregate { backing: OwnerSource::Formal(slot), field: Some(_) }), _, Some(_))) if *whole =>
                    Some(Value::RawCell { point: id, owner: Some(*slot) }),
                Some((Some(Value::ScalarCell), _, Some(_))) if *whole =>
                    Some(Value::RawCell { point: id, owner: None }),
                binding => {
                    result.account_raw(id, binding.and_then(|(value, _, _)| value.as_ref()));
                    self.views.get(&id).map(|&base| Value::View(OwnerSource::Allocation(base)))
                }

            }
        } else if self.scalar_cells.contains(&id) {
            Some(Value::ScalarCell)
        } else if let Some(&base) = self.views.get(&id) {
            Some(Value::View(OwnerSource::Allocation(base)))
        } else if self.plain_literals.contains(&id) {
            Some(Value::Plain(id))
        } else if let Some(inputs) = self.literals.get(&id) {
            let mut member = None;
            for &(field, value) in inputs {
                let next = match state.values.get(&value) {
                    Some(Value::View(backing)) => Value::Aggregate { backing: *backing, field: Some(field) },
                    Some(value @ (Value::Aggregate { .. } | Value::RawFormal(_) | Value::ReadOffset(_) | Value::RawCell { .. })) => {
                        result.account_raw(id, Some(value));
                        Value::Unknown
                    }
                    Some(value @ Value::ReceiptLoan { .. }) => {
                        result.reject_receipt_loan(id, Some(value));
                        continue;
                    }
                    Some(Value::Unknown) => Value::Unknown,
                    Some(Value::Plain(_) | Value::CheckedRawNull | Value::CheckedNullDescriptor | Value::ScalarCell) | None => continue,
                };
                member = Some(if let Some(previous) = member {
                    result.account_raw(id, Some(&previous));
                    result.account_raw(id, Some(&next));
                    Value::Unknown
                } else {
                    next
                });
            }
            if member.is_none() && !self.checked_producer_arms.is_empty() {
                if self.checked_nullable_literals.get(&id).is_some_and(|binding|
                    matches!(state.bindings.get(binding), Some((Some(Value::CheckedRawNull), _, _))))
                {
                    member = Some(Value::CheckedNullDescriptor);
                }
            }
            member
        } else {
            match &point.kind {
                CfgPointKind::Release { .. } | CfgPointKind::Invalidate { .. } => {
                    result.multi_disqualifying_effect = true;
                    None
                }
                CfgPointKind::Borrow { place, .. } => {
                    state.forget_plain(&place.binding);
                    let value = state.bindings.get(&place.binding).and_then(|(value, _, _)| value.as_ref());
                    result.account_raw(id, value);
                    let (call, root) = match value {
                        Some(Value::Aggregate { backing: OwnerSource::Call(call), .. }) => (Some(*call), id),
                        Some(Value::Aggregate { backing: OwnerSource::CallOutput(..), .. }) => {
                            result.unsupported.insert(id);
                            (None, id)
                        },
                        Some(Value::ReceiptLoan { call, root }) => (Some(*call), *root),
                        _ => (None, id),
                    };
                    call.map(|call| {
                        let loan = Value::ReceiptLoan { call, root };
                        if !state.holds_receipt(points, call, root) {
                            result.reject_receipt_loan(id, Some(&loan));
                        }
                        loan
                    })
                }
                CfgPointKind::Read { binding } => {
                    state.bindings.get(binding).and_then(|(value, _, _)| *value)
                        .filter(|value| !matches!(value, Value::CheckedRawNull | Value::CheckedNullDescriptor))
                }
                CfgPointKind::ReadPlace { candidates, .. }
                    if self.projected_reads.contains_key(&id) =>
                {
                    let mut chosen = None;
                    for place in candidates {
                        let Some(value) = state.bindings.get(&place.binding).and_then(|(value, _, _)| value.as_ref()) else {
                            continue;
                        };
                        let projected = match (value, place.projections.as_slice()) {
                            (
                                Value::Aggregate {
                                    backing,
                                    field: Some(field),
                                },
                                [ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(
                                    actual,
                                ))],
                            ) if sites.structure.literal_fields.get(field) == Some(actual) => {
                                Some(Value::View(*backing))
                            }
                            (
                                Value::Aggregate { backing: OwnerSource::Formal(_), .. },
                                [ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(_))],
                            ) if self.projected_reads.get(&id) == Some(&true) => {
                                let Value::Aggregate { backing, .. } = value else { unreachable!() };
                                Some(Value::View(*backing))
                            }
                            (Value::Aggregate { .. }, []) => Some(*value),
                            (Value::CheckedRawNull | Value::CheckedNullDescriptor, _) => None,
                            (_, []) => Some(*value),
                            (Value::Plain(_), _) => None,
                            _ => {
                                result.account_raw(id, Some(value));
                                Some(Value::Unknown)
                            }
                        };
                        if let Some(projected) = projected {
                            if let Value::View(OwnerSource::Formal(owner)) = projected {
                                if !matches!(place.projections.as_slice(),
                                    [ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(field))]
                                        if self.read_fields.get(&owner) == Some(field))
                                {
                                    result.read_invalid.entry(ReadSource::Owner(owner)).or_insert(id);
                                }
                            }
                            chosen = Some(if let Some(previous) = chosen {
                                result.account_raw(id, Some(&previous));
                                result.account_raw(id, Some(&projected));
                                Value::Unknown
                            } else {
                                projected
                            });
                        }
                    }
                    chosen
                }
                CfgPointKind::Bind { binding } => {
                    if let Some(&(rhs, position)) = self.installations.get(&id) {
                        match state.values.get(&rhs) {
                            Some(Value::Aggregate { backing: OwnerSource::Formal(_), field: Some(_) }) if self.carrier_literals.contains(&rhs) => {}
                            Some(Value::Aggregate { backing: OwnerSource::CallOutput(call, lane), field: None })
                                if self.exact_multi_initializer(rhs, *call, *lane)
                                    && result.multi_result_bindings.get(call).and_then(|receivers| receivers.get(*lane)) == Some(binding) => {}
                            value => result.account_raw(id, value),
                        }
                        let value = if !self.checked_producer_arms.is_empty() && self.checked_raw_bindings.contains(&id) {
                            Some(Value::CheckedRawNull)
                        } else {
                            state.values.get(&rhs).copied().filter(|value| !matches!(value, Value::Plain(origin) if *origin != rhs))
                        };
                        if !self.receipt_aliases.contains(&id) || matches!(value, Some(Value::ReceiptLoan { .. })) {
                            if matches!(value, Some(Value::Aggregate { backing: OwnerSource::Call(producer), field: None }) if producer == rhs) {
                                result.direct_receipt_bindings.entry(rhs).or_insert_with(|| (id, binding.clone()));
                            }
                            state.bindings.insert(binding.clone(), (value, point.scope, Some(position)));
                        }
                    }
                    None
                }
                CfgPointKind::Assign {
                    target, rhs_point, ..
                } => {
                    for value in state.bindings.get(&target.binding).and_then(|(value, _, _)| value.as_ref()).into_iter().chain(state.values.get(rhs_point)) {
                        result.account_raw(id, Some(value));
                    }
                    let rhs = state.values.get(rhs_point);
                    if result.reject_receipt_loan(id, rhs) {
                        // An assignment is not a supported proof of a local loan alias.
                    } else if target.projections.is_empty() {
                        let source = rhs.copied().filter(|value| !matches!(value, Value::Plain(_)));
                        if let Some((previous, _, _)) = state.bindings.get(&target.binding) {
                            if matches!(previous, Some(Value::Aggregate { .. })) {
                                result.unsupported.insert(id);
                            }
                        }
                        if let Some(source) = source {
                            if matches!(source, Value::Aggregate { .. }) {
                                result.unsupported.insert(id);
                            }
                            let (scope, position) = state
                                .bindings
                                .get(&target.binding)
                                .map(|(_, scope, position)| (*scope, *position))
                                .unwrap_or((point.scope, None));
                            state
                                .bindings
                                .insert(target.binding.clone(), (Some(source), scope, position));
                        } else if let Some((value, _, _)) = state.bindings.get_mut(&target.binding)
                        {
                            *value = None;
                        }
                    } else if self.receipt_scalar_field_writes.contains_key(&id) && rhs.is_none()
                        && matches!(state.bindings.get(&target.binding),
                            Some((Some(Value::Aggregate { backing: backing @ OwnerSource::Call(_), field: None }), _, Some(_)))
                                if !state.moved.contains(backing))
                    {
                        // Associate the exact typed write with the underlying owner
                        // only after establishing the live receipt on this edge.
                        if matches!(sites.boundary.root_outputs.as_slice(), [RootOutputType { ty: ScalarType::Struct(_), .. }])
                            && matches!(points.get(rhs_point.0).map(|point| &point.kind), Some(CfgPointKind::Evaluate(
                                ScalarExpression::Boolean { .. } | ScalarExpression::Char { .. } |
                                ScalarExpression::Integer { .. } | ScalarExpression::Float { .. })))
                        {
                            let Some((Some(Value::Aggregate { backing: OwnerSource::Call(producer), .. }), _, _)) =
                                state.bindings.get(&target.binding) else { unreachable!("validated scalar receipt target") };
                            let (rhs, destination) = self.receipt_scalar_field_writes[&id];
                            let receipt = Some((rhs, destination, *producer));
                            result.scalar_receipt_writes.entry(id).and_modify(|known| {
                                if *known != receipt { *known = None; }
                            }).or_insert(receipt);
                        }
                    } else if let Some((value @ Some(Value::Plain(_) | Value::CheckedRawNull | Value::CheckedNullDescriptor), _, _)) = state.bindings.get_mut(&target.binding) {
                        *value = None;
                    } else if state
                        .bindings
                        .get(&target.binding)
                        .is_some_and(|(v, _, _)| v.is_some())
                        || state.values.contains_key(rhs_point)
                    {
                        result.unsupported.insert(id);
                    }
                    None
                }
                CfgPointKind::Move { place, owner, .. } => {
                    if state
                        .bindings
                        .get(owner)
                        .is_some_and(|(value, _, _)| matches!(value, Some(Value::Aggregate { .. } | Value::Plain(_))))
                    {
                        if place.projections.is_empty() {
                            match state.bindings.remove(owner).and_then(|(value, _, _)| value) {
                                Some(Value::Aggregate { backing: OwnerSource::Formal(slot), field: None })
                                    if (self.formal_forward_shape.is_some_and(|(moved, _)| moved == id)
                                        || self.multi_formal_forward_shape.as_ref().is_some_and(|shape|
                                            shape.lanes.get(&id).is_some_and(|&(source, _)| source == slot)))
                                        && self.formals.get(&slot) == Some(owner) => {
                                    state.input_moves.insert(id, InputOrigin::Formal(slot));
                                }
                                Some(Value::Aggregate { backing: OwnerSource::Formal(slot), field: None })
                                    if self.formals.len() == 1 && self.raw_formals.is_empty()
                                        && self.formals.get(&slot) == Some(owner)
                                        && self.conditional_formal_moves.contains_key(&id) =>
                                {
                                    state.input_moves.insert(id, InputOrigin::ConditionalFormal(slot));
                                }
                                Some(Value::Aggregate { backing, .. }) => {
                                    state.input_moves.insert(id, InputOrigin::Owner(backing));
                                    if let OwnerSource::Formal(slot) = backing {
                                        result.formal_unsupported.insert(slot);
                                    }
                                }
                                Some(Value::Plain(origin)) => { state.input_moves.insert(id, InputOrigin::Plain(origin)); }
                                _ => {}
                            }
                        } else {
                            result.unsupported.insert(id);
                        }
                    }
                    None
                }
                CfgPointKind::AssignThrough { rhs_point, .. } => {
                    result.multi_disqualifying_effect = true;
                    let value = state.values.get(rhs_point);
                    result.account_raw(id, value);
                    if !result.reject_receipt_loan(id, value) && value.is_some() {
                        result.unsupported.insert(id);
                    }
                    None
                }
                CfgPointKind::Call { output, .. } if *output != 0 && self.multi_owner_projections.contains_key(&id) => {
                    let &(call, lane) = self.multi_owner_projections.get(&id).expect("selected output");
                    (*output == lane).then_some(Value::Aggregate { backing: OwnerSource::CallOutput(call, lane), field: None })
                }
                CfgPointKind::Call { output: 1, .. } => self.secondary_owner_outputs.get(&id)
                    .map(|&producer| Value::Aggregate { backing: OwnerSource::Call(producer), field: None }),
                CfgPointKind::Call {
                    output: 0,
                    target,
                    argument_points,
                    ..
                } => {
                    let mut allowed_raw = None;
                    if let Some((slots, declared_unsafe)) = self.raw_calls.get(&id) {
                        if slots.len() == 2 {
                            let raw = [state.values.get(&argument_points[slots[0]]), state.values.get(&argument_points[slots[1]])];
                            match (target, raw) {
                                (ResolvedCallTarget::ExternCallable { .. }, [Some(Value::RawFormal(left)), Some(Value::RawFormal(right))])
                                    if *declared_unsafe && left != right => {
                                        result.raw_terminals.insert((id, vec![*left, *right]));
                                        allowed_raw = Some(slots);
                                    }
                                (ResolvedCallTarget::ModuleCallable { .. }, [Some(Value::RawCell { point: a, owner: left }), Some(Value::RawCell { point: b, owner: right })])
                                    if left.is_some() != right.is_some()
                                        && self.raw_addresses.get(a).map(|(root, _)| root) != self.raw_addresses.get(b).map(|(root, _)| root)
                                        && [(*a, *left), (*b, *right)].into_iter().all(|(point, owner)| {
                                            self.raw_addresses.get(&point).and_then(|(root, _)| state.bindings.get(root))
                                                .is_some_and(|(value, _, position)| position.is_some() && match (value, owner) {
                                                    (Some(Value::Aggregate { backing: OwnerSource::Formal(actual), field: Some(_) }), Some(owner)) => *actual == owner,
                                                    (Some(Value::ScalarCell), None) => true,
                                                    _ => false,
                                                })
                                        }) => {
                                        result.raw_uses.insert((id, left.or(*right).expect("one owning carrier"), slots.clone()));
                                        allowed_raw = Some(slots);
                                    }
                                _ => {}
                            }
                        }
                    }
                    let moves = self.input_moves.get(&id);
                    let ordinary_read = self.read_calls.get(&id);
                    let mut offset = None;
                    for (slot, argument) in argument_points.iter().enumerate() {
                        let value = state.values.get(argument);
                        if let (0, Some(&(checked_argument, ordinal)), Some(Value::ReceiptLoan { call, root })) =
                            (slot, self.receipt_loan_read_calls.get(&id), value)
                        {
                            if checked_argument == *argument && state.holds_receipt(points, *call, *root) {
                                // Keep the checked loan transient, but retain exact evidence
                                // for a linear borrowÔåÆcall owning return corridor.
                                if root == argument && matches!(target,
                                    ResolvedCallTarget::ModuleCallable { concrete: ConcreteCallSelection::Declaration, .. })
                                {
                                    let receipt = Some((ordinal, *root, *call));
                                    result.immediate_receipt_reads.entry(id).and_modify(|known| {
                                        if *known != receipt { *known = None; }
                                    }).or_insert(receipt);
                                }
                                continue;
                            }
                        }
                        if result.reject_receipt_loan(id, value) {
                            continue;
                        }
                        if ordinary_read.is_some() && matches!(value, Some(Value::RawFormal(_))) {
                            result.invalidate_raw(id);
                        }
                        if let Some(source) = value.and_then(|value| value.read_source()) {
                            let live = match source {
                                ReadSource::Formal(_) => true,
                                ReadSource::Owner(owner) | ReadSource::Carrier(owner) => !state.moved.contains(&OwnerSource::Formal(owner))
                                    && self.formals.get(&owner).and_then(|binding| state.bindings.get(binding))
                                        .is_some_and(|(value, _, _)| matches!(value, Some(Value::Aggregate {
                                            backing: OwnerSource::Formal(actual), field: None
                                        }) if *actual == owner)),
                            };
                            if live {
                                match ordinary_read {
                                    Some(ReadCall::Offset) if slot == 0 => {
                                        result.read_active.insert(source);
                                        offset = Some(Value::ReadOffset(source));
                                        continue;
                                    }
                                    Some(ReadCall::Load) if slot == 0 => {
                                        result.read_loads.insert(source);
                                        continue;
                                    }
                                    Some(ReadCall::Direct) if self.raw_calls.get(&id)
                                        .is_some_and(|(slots, _)| slots.contains(&slot)) => {
                                        result.read_active.insert(source);
                                        result.read_edges.entry(source).or_default().insert((id, slot));
                                        continue;
                                    }
                                    _ => {}
                                }
                            }
                            result.read_invalid.entry(source).or_insert(id);
                        }
                        match value {
                            Some(Value::RawFormal(_)) if allowed_raw.is_some_and(|allowed| allowed.contains(&slot)) => continue,
                            Some(Value::RawCell { .. }) if allowed_raw.is_some_and(|allowed| allowed.contains(&slot)) => continue,
                            Some(value @ (Value::RawFormal(_) | Value::ReadOffset(_) | Value::RawCell { .. })) => result.account_raw(id, Some(value)),
                            _ => {}
                        }
                        let backing = match value {
                            Some(Value::Aggregate { backing, .. } | Value::View(backing)) => Some(*backing),
                            _ => None,
                        };
                        if let Some((ordinal, actual_moves)) = moves {
                            if let Some(&moved) = actual_moves.get(&slot) {
                                let actual = match value {
                                    Some(Value::Aggregate { backing, .. }) => Some(InputOrigin::Owner(*backing)),
                                    Some(Value::Plain(origin)) => Some(InputOrigin::Plain(*origin)),
                                    _ => None,
                                };
                                let source = match moved {
                                    ArgumentProvenance::WholeMove(moved) => state.input_moves.remove(&moved).filter(|owner| {
                                        if let InputOrigin::Formal(formal) = owner {
                                            (self.formal_forward_shape == Some((moved, id))
                                                || self.multi_formal_forward_shape.as_ref().is_some_and(|shape|
                                                    shape.call == id && shape.lanes.get(&moved) == Some(&(*formal, slot))))
                                                && actual == Some(InputOrigin::Owner(OwnerSource::Formal(*formal)))
                                        } else if let InputOrigin::ConditionalFormal(formal) = owner {
                                            self.conditional_formal_moves.get(&moved) == Some(&id)
                                                && actual == Some(InputOrigin::Owner(OwnerSource::Formal(*formal)))
                                        } else {
                                            Some(*owner) == actual
                                        }
                                    }),
                                    ArgumentProvenance::Immediate(producer) if *argument == producer
                                        && actual == Some(InputOrigin::Owner(OwnerSource::Call(producer)))
                                        && matches!(target, ResolvedCallTarget::ModuleCallable { .. })
                                        && state.pending_temporaries.remove(&producer).is_some() => {
                                        Some(InputOrigin::Immediate(producer))
                                    }
                                    ArgumentProvenance::Immediate(_) => None,
                                    ArgumentProvenance::Unmoved => actual.filter(|origin| matches!(origin, InputOrigin::Plain(point) if *point == *argument)),
                                };
                                result.inputs.entry((id, ordinal.0, slot, moved)).or_default().insert(source);
                                if let Some(InputOrigin::Formal(formal)) = source {
                                    if self.multi_formal_forward_shape.as_ref().is_some_and(|shape| shape.call == id) {
                                        if result.multi_formal_forward.insert((id, ordinal.0, slot), formal)
                                            .is_some_and(|old| old != formal)
                                        {
                                            result.formal_unsupported.insert(formal);
                                        }
                                    } else {
                                        let transfer = (formal, id, ordinal.0, slot);
                                        if result.formal_forward.is_some_and(|old| old != transfer) {
                                            result.formal_unsupported.insert(formal);
                                        }
                                        result.formal_forward = Some(transfer);
                                    }
                                    continue;
                                }
                                if let (Some(InputOrigin::ConditionalFormal(formal)), ArgumentProvenance::WholeMove(moved)) = (source, moved) {
                                    let transfer = (formal, id, ordinal.0, slot, moved);
                                    if result.conditional_formal_inputs.insert((id, ordinal.0, slot), formal)
                                        .is_some_and(|old| old != formal)
                                    {
                                        result.formal_unsupported.insert(formal);
                                    }
                                    result.conditional_formal_forwards.insert(transfer);
                                    continue;
                                }
                                if matches!(source, Some(InputOrigin::Owner(OwnerSource::Call(_)) | InputOrigin::Immediate(_) | InputOrigin::Plain(_))) && matches!(target, ResolvedCallTarget::ModuleCallable { .. }) {
                                    continue;
                                }
                            }
                        }
                        if !matches!(target, ResolvedCallTarget::Core(CoreOperationId::Load)) {
                            match backing {
                                Some(OwnerSource::Formal(formal)) => { result.formal_unsupported.insert(formal); }
                                _ if value.is_some_and(|value| !matches!(value, Value::Plain(_) | Value::ScalarCell | Value::RawFormal(_) | Value::RawCell { .. })) => { result.unsupported.insert(id); }
                                _ => {}
                            }
                        }
                    }
                    if matches!(target, ResolvedCallTarget::ModuleCallable { .. }) {
                        for producer in state.pending_temporaries.keys() {
                            result.crossed_temporary_calls.entry(*producer).or_default().insert(id);
                        }
                    }
                    if self.temporary_arguments.contains(&id) {
                        state.pending_temporaries.insert(id, point.scope);
                    }
                    offset.or_else(|| self.multi_owner_calls.contains_key(&id).then_some(Value::Aggregate {
                        backing: OwnerSource::CallOutput(id, 0), field: None,
                    })).or_else(|| (self.calls.contains_key(&id) && !self.secondary_owner_calls.contains(&id)).then_some(Value::Aggregate {
                        backing: OwnerSource::Call(id),
                        field: None,
                    }))
                }
                CfgPointKind::ConditionalOutput {
                    then_point,
                    else_point,
                } => {
                    let values = (state.values.get(then_point), state.values.get(else_point));
                    if let Some(MixedArmProjection { blocks, .. }) = self.mixed_arm_projection.filter(|shape| shape.owner_projection == id) {
                        match values {
                            (Some(value), None) | (None, Some(value)) => {
                                let arm = usize::from(values.0.is_none());
                                let backing = match value {
                                    Value::Aggregate { backing: OwnerSource::Allocation(point), .. }
                                        if !state.moved.contains(&OwnerSource::Allocation(*point))
                                            && self.allocation_slots.get(point).is_some_and(|(block, _)| *block == blocks[arm].0)
                                        => Some(*point),
                                    _ => None,
                                };
                                result.mixed_arm_backings[arm].observe(backing);
                            }
                            _ => {
                                for arm in &mut result.mixed_arm_backings {
                                    arm.observe(None);
                                }
                            }
                        }
                    }
                    match values {
                        (Some(value), None) | (None, Some(value)) => {
                            result.account_raw(id, Some(value));
                            Some(*value)
                        }
                        (None, None) => None,
                        (Some(left), Some(right)) => {
                            result.account_raw(id, Some(left));
                            result.account_raw(id, Some(right));
                            let receipt = result.reject_receipt_loan(id, Some(left))
                                | result.reject_receipt_loan(id, Some(right));
                            (!receipt).then_some(Value::Unknown)
                        }
                    }
                }
                CfgPointKind::ReturnOutput { value_point, output, .. } => {
                    let return_value = state.values.get(value_point);
                    if !self.multi_forwarder || !matches!(return_value,
                        Some(Value::Aggregate { backing: OwnerSource::CallOutput(_, lane), field: None }) if lane == output)
                    {
                        result.account_raw(id, return_value);
                    }
                    let returning = match return_value {
                        Some(Value::Aggregate { backing, .. }) => {
                            if let OwnerSource::Formal(slot) = backing {
                                result.formal_unsupported.insert(*slot);
                            }
                            state.moved.insert(*backing);
                            Some(*backing)
                        }
                        Some(Value::ReceiptLoan { .. }) => {
                            result.reject_receipt_loan(id, return_value);
                            None
                        }
                        Some(Value::View(_) | Value::Unknown) => {
                            result.unsupported.insert(id);
                            None
                        }
                        Some(Value::RawFormal(_) | Value::ReadOffset(_) | Value::RawCell { .. }) => None,
                        Some(Value::Plain(_) | Value::CheckedRawNull | Value::CheckedNullDescriptor | Value::ScalarCell) | None => None,
                    };
                    result.returns.entry(id).or_default().insert(returning);
                    None
                }
                CfgPointKind::ScopeExit => {
                    let exit = self.scope_exits.get(&id);
                    let mut live = BTreeSet::new();
                    state.bindings.retain(|binding, (value, owner_scope, position)| {
                        if *owner_scope != point.scope {
                            return true;
                        }
                        // A field-backed carrier can use an owner's storage but
                        // is not a whole Call or Formal receipt to release.
                        if let Some(Value::Aggregate { backing, field: None }) = value {
                            let installed = match backing {
                                OwnerSource::Formal(_) => true,
                                OwnerSource::Call(_) | OwnerSource::CallOutput(..) => position.is_some(),
                                OwnerSource::Allocation(_) => false,
                            };
                            if exit.is_some() && installed && !state.moved.contains(backing) {
                                live.insert((*backing, binding.clone()));
                            }
                        }
                        false
                    });
                    if let Some(exit) = exit {
                        result.endpoints.entry((id, exit.0)).or_default().observe(live);
                    }
                    None
                }
                _ => None,
            }
        };
        if let Some(value) = value {
            if let Some(source) = value.read_source() {
                if !self.read_consumers.contains(&id) {
                    result.read_invalid.entry(source).or_insert(id);
                }
            }
        }
        if let Some(&ordinal) = self.structured_local_candidates.get(&id) {
            let backing = match value {
                Some(Value::Aggregate { backing: OwnerSource::Allocation(allocation), field: Some(_) })
                    if !state.moved.contains(&OwnerSource::Allocation(allocation)) =>
                    Some((id, allocation)),
                _ => None,
            };
            result.structured_local_backings.entry(ordinal.0).and_modify(|known| {
                if *known != backing { *known = None; }
            }).or_insert(backing);
        }
        state.record_value(id, value, value_deadlines);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ClosedReturn {
    MixedBranch,
    MultipleAllocations,
    MultipleForward,
    MixedSelected { lanes: MixedOwnerResultLanes, call: usize, outputs: [usize; 2] },
    Allocation { block: usize, item: usize },
    Forward { call: OccurrenceOrdinal },
    Recommit { call: usize, output: usize },
    NamedRoot { call: usize, output: usize },
    Structured { output: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ClosedCall {
    Receive,
    Forward,
    ResultArm,
    LocalChoiceArm(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ClosedInput {
    Transfer(usize),
    ForwardFormal(usize),
    ForwardFormalDeferred(usize),
    Plain,
}

#[derive(Clone, Debug)]
pub(crate) enum ClosedInputArguments {
    One((usize, ClosedInput)),
    Multiple(Vec<(usize, ClosedInput)>),
}

impl ClosedInputArguments {
    pub(crate) fn as_slice(&self) -> &[(usize, ClosedInput)] {
        match self {
            Self::One(lane) => std::slice::from_ref(lane),
            Self::Multiple(lanes) => lanes,
        }
    }

    fn append(&mut self, lane: (usize, ClosedInput)) -> bool {
        if self.as_slice().last().is_some_and(|last| last.0 >= lane.0) {
            return false;
        }
        match self {
            Self::One(first) => *self = Self::Multiple(vec![*first, lane]),
            Self::Multiple(lanes) => lanes.push(lane),
        }
        true
    }
}

/// Origin of the existing allocation, not the current value of its binding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct OriginalArrayReceipt {
    origin: CfgPointId,
    pub(crate) allocation: (usize, usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ClosedLocalArrayRelease {
    pub(crate) receipt: OriginalArrayReceipt,
    pub(crate) arm: usize,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct ClosedCheckedBacking {
    pub(crate) receipt: OriginalArrayReceipt,
    pub(crate) arms: [usize; 2],
    pub(crate) failure: Option<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ClosedLiteralArrayUnit {
    pub(crate) expression: usize,
    pub(crate) writer_block: usize,
    pub(crate) writer_side: ArrayWriterSide,
    pub(crate) retained_block: Option<usize>,
    pub(crate) other_writer: Option<ClosedLiteralArrayWrite>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ClosedLiteralArrayWrite {
    pub(crate) call: usize,
    pub(crate) destination: usize,
    pub(crate) extent: ReplacementArrayExtent,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ClosedLiteralArray {
    FreshLeaf {
        receipt: OriginalArrayReceipt,
        length_occurrence: usize,
        extent: FreshArrayExtent,
        output: usize,
    },
    Replacement {
        original: OriginalArrayReceipt,
        original_length_occurrence: usize,
        original_elements: u64,
        call: usize,
        destination: usize,
        exit: CfgPointId,
        block: usize,
        extent: ReplacementArrayExtent,
        unit: Option<ClosedLiteralArrayUnit>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ClosedFreshRecommit {
    pub(crate) destination: usize,
    pub(crate) size: RecommittedArrayExtent,
    pub(crate) argument: Option<usize>,
    pub(crate) forward: bool,
}

#[derive(Debug)]
pub(crate) struct ClosedMultiReceive {
    pub(crate) width: usize,
    pub(crate) retained: Vec<ByteSpan>,
}

#[derive(Debug)]
pub(crate) struct ClosedOwnerRelease {
    pub(crate) receipt: usize,
    pub(crate) output_lane: Option<usize>,
    pub(crate) guard: Option<usize>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ReceiptGate {
    #[default]
    Retained,
    Transferred,
    Guard(usize),
}

#[derive(Debug, Default)]
pub(crate) struct ClosedConditionalInputs {
    pub(crate) guards: Vec<(usize, [ReceiptGate; 2])>,
    pub(crate) consumed_on_both_arms: Vec<usize>,
}

#[derive(Debug)]
pub(crate) struct ClosedIndexedSnapshot<Storage = SourceSpan> {
    pub(crate) value: usize,
    pub(crate) place: usize,
    pub(crate) base: usize,
    pub(crate) index: usize,
    pub(crate) storage: Storage,
    pub(crate) length: u64,
}

impl ClosedIndexedSnapshot<&SourceSpan> {
    fn into_owned(self) -> ClosedIndexedSnapshot {
        ClosedIndexedSnapshot {
            value: self.value, place: self.place, base: self.base, index: self.index,
            storage: self.storage.clone(), length: self.length,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct ClosedWidenedRebind {
    pub(crate) point: CfgPointId,
    pub(crate) source: ByteSpan,
    pub(crate) target: ByteSpan,
}

#[derive(Clone, Debug)]
pub(crate) enum FixedViewBacking {
    Origin { binding: ByteSpan, record: usize, array: ScalarType },
    Forward { call: usize },
}

type FixedViewUnsignedRange = (u64, u64);

fn fixed_view_scalar_value<'expression>(
    sites: &FunctionCallSites, expression: &'expression ScalarExpression, ordinal: OccurrenceOrdinal,
    available: &HashMap<ByteSpan, FixedViewUnsignedRange>, source: &SourceIdentity, function_span: ByteSpan,
) -> Option<FixedViewUnsignedRange> {
    enum Task<'a> {
        Visit(&'a ScalarExpression, OccurrenceOrdinal),
        Binary {
            operator: &'a BinaryOperator,
            direct_unsigned_names: bool,
            boolean: bool,
            maximum: u64,
        },
        Join(u64),
    }
    struct Range {
        low: u64,
        high: u64,
        // The emitter chooses signedness for division/remainder using
        // the leftmost authored operand. Retain that fact during folding
        // rather than revisiting the whole left spine for every operation.
        unsigned_left_origin: bool,
    }
    let checked = &sites.structure.checked_types.expressions;
    let mut pending = vec![Task::Visit(expression, ordinal)];
    let mut values = Vec::<Range>::new();
    while let Some(task) = pending.pop() {
        let (range, maximum) = match task {
            Task::Visit(expression, ordinal) => {
                let output = checked.get(&ordinal)?;
                let maximum = match output {
                    ScalarType::Bool => 1,
                    ScalarType::U8 => u8::MAX.into(),
                    ScalarType::U16 => u16::MAX.into(),
                    ScalarType::U32 => u32::MAX.into(),
                    ScalarType::U64 => u64::MAX,
                    _ => return None,
                };
                let boolean = *output == ScalarType::Bool;
                let child = |edge| match sites.structure.edges.get(&(OccurrenceParent::Expression(ordinal), edge)) {
                    Some(OccurrenceNode::Expression(value)) => Some(*value),
                    _ => None,
                };
                let branch = |syntax: &'expression ScalarBlock, edge| {
                    let [ScalarBlockItem::Expression(value)] = syntax.items.as_slice() else { return None; };
                    if syntax.unsafe_context { return None; }
                    let Some(OccurrenceNode::Block(block)) =
                        sites.structure.edges.get(&(OccurrenceParent::Expression(ordinal), edge)) else { return None; };
                    let Some(OccurrenceNode::Expression(output)) = sites.structure.edges.get(&(
                        OccurrenceParent::Block(*block), OccurrenceEdge::FinalOutput { item: 0, output: 0 },
                    )) else { return None; };
                    Some((value, *output))
                };
                let unsigned = |id| matches!(checked.get(&id),
                    Some(ScalarType::U8 | ScalarType::U16 | ScalarType::U32 | ScalarType::U64));
                let (low, high, unsigned_left_origin) = match expression {
                    ScalarExpression::Integer { value, .. } if !boolean => {
                        let exact = u64::try_from(value).ok()?;
                        (exact, exact, false)
                    }
                    ScalarExpression::Boolean { value, .. } if boolean => {
                        let exact = u64::from(*value);
                        (exact, exact, false)
                    }
                    ScalarExpression::Name { .. } => {
                        let Some(PlainNameIdentity::Lexical(id)) = sites.prepared_plain_name(ordinal) else { return None; };
                        if &id.source != source || id.function_span != function_span { return None; }
                        let &(low, high) = available.get(&id.declaration_span)?;
                        (low, high, unsigned(ordinal))
                    }
                    ScalarExpression::Binary { operator, left, right, .. } => {
                        let left_id = child(OccurrenceEdge::BinaryLeft)?;
                        let right_id = child(OccurrenceEdge::BinaryRight)?;
                        let direct_unsigned_names = matches!(left.as_ref(), ScalarExpression::Name { .. }) && unsigned(left_id)
                            && matches!(right.as_ref(), ScalarExpression::Name { .. }) && unsigned(right_id);
                        pending.push(Task::Binary { operator, direct_unsigned_names, boolean, maximum });
                        pending.push(Task::Visit(right, right_id));
                        pending.push(Task::Visit(left, left_id));
                        continue;
                    }
                    ScalarExpression::If { condition, then_branch, else_branch, .. } => {
                        let guard = child(OccurrenceEdge::Condition)?;
                        if checked.get(&guard) != Some(&ScalarType::Bool) { return None; }
                        let (left, left_id) = branch(then_branch, OccurrenceEdge::ThenBranch)?;
                        let (right, right_id) = branch(else_branch, OccurrenceEdge::ElseBranch)?;
                        pending.push(Task::Join(maximum));
                        pending.push(Task::Visit(right, right_id));
                        pending.push(Task::Visit(left, left_id));
                        pending.push(Task::Visit(condition, guard));
                        continue;
                    }
                    _ => return None,
                };
                (Range { low, high, unsigned_left_origin }, maximum)
            }
            Task::Binary { operator, direct_unsigned_names, boolean, maximum } => {
                let operand = values.pop()?;
                let left = values.pop()?;
                let exactly_nonzero = operand.low == operand.high && operand.low != 0;
                let (low, high) = match operator {
                    BinaryOperator::GreaterEqual if boolean && direct_unsigned_names => (0, 1),
                    BinaryOperator::Add if !boolean => (
                        left.low.checked_add(operand.low)?, left.high.checked_add(operand.high)?,
                    ),
                    BinaryOperator::Divide if !boolean && left.unsigned_left_origin && exactly_nonzero =>
                        (left.low / operand.low, left.high / operand.low),
                    BinaryOperator::Remainder if !boolean && left.unsigned_left_origin && exactly_nonzero =>
                        (0, left.high.min(operand.low - 1)),
                    _ => return None,
                };
                (Range { low, high, unsigned_left_origin: left.unsigned_left_origin }, maximum)
            }
            Task::Join(maximum) => {
                let right = values.pop()?;
                let left = values.pop()?;
                values.pop()?; // Both possible results and the typed guard are proven.
                (Range { low: left.low.min(right.low), high: left.high.max(right.high), unsigned_left_origin: false }, maximum)
            }
        };
        if range.high > maximum { return None; }
        values.push(range);
    }
    let [range] = values.as_slice() else { return None; };
    Some((range.low, range.high))
}

fn exact_fixed_view_arguments(body: &Body<'_>, function: &ScalarFunction, call: OccurrenceOrdinal, types: &[ScalarType], formal_offset: usize) -> bool {
    let Some(signature) = body.sites.checked_call_signatures.get(&call) else { return false; };
    if signature.parameters != types { return false; }
    types.iter().enumerate().all(|(slot, ty)| {
        let Some(formal) = body.sites.boundary.parameters.get(formal_offset + slot) else { return false; };
        let Some(OccurrenceNode::Expression(actual)) = body.sites.structure.edges.get(&(
            OccurrenceParent::Expression(call), OccurrenceEdge::CallArgument(slot),
        )) else { return false; };
        formal.ty == *ty && body.sites.structure.checked_types.expressions.get(actual) == Some(ty)
            && matches!(body.sites.prepared_plain_name(*actual), Some(PlainNameIdentity::Lexical(id))
                if &id.source == body.source && id.function_span == function.span && id.declaration_span == formal.span)
    })
}

fn seal_fixed_view_backing<'a>(
    reservations: &AggregateReservations,
    module_at: &impl Fn(usize) -> Option<ModuleInput<'a>>,
    bodies: &BTreeMap<BodyKey, Body<'_>>,
    declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    result: &mut ClosedAggregates,
) -> Result<(), String> {
    let function = |(module, item, arm): BodyKey| {
        let input = module_at(module)?;
        let ScalarItem::Function(definition) = input.items.get(item)? else { return None; };
        let selected = arm.map_or(Some(definition), |index| definition.overload_arms.get(index))?;
        Some((definition, selected))
    };
    let expression = |sites: &FunctionCallSites, parent, edge| match sites.structure.edges.get(&(parent, edge)) {
        Some(OccurrenceNode::Expression(expression)) => Some(*expression),
        _ => None,
    };
    let block_output = |sites: &FunctionCallSites, block: BlockOrdinal, item| {
        expression(sites, OccurrenceParent::Block(block), OccurrenceEdge::FinalOutput { item, output: 0 })
    };
    let block_child = |sites: &FunctionCallSites, ordinal| match sites.structure.edges.get(&(
        OccurrenceParent::Expression(ordinal), OccurrenceEdge::BlockBody,
    )) {
        Some(OccurrenceNode::Block(block)) => Some(*block),
        _ => None,
    };
    let place_edge = |sites: &FunctionCallSites, parent, edge| match sites.structure.edges.get(&(parent, edge)) {
        Some(OccurrenceNode::Place(place)) => Some(*place),
        _ => None,
    };
    let incoming = |target: BodyKey| -> Option<(BodyKey, Vec<OccurrenceOrdinal>)> {
        let (declaration, _) = function(target)?;
        let source = bodies.get(&target)?.source;
        let mut user = None;
        let mut calls = Vec::new();
        for &module in &reservations.modules {
            let input = module_at(module)?;
            let ModuleInitializationDetail::Occurrences(topology) = &input.calls.initialization.detail else { continue; };
            if topology.callable_escapes.iter().any(|escape| &escape.source == source && escape.range == declaration.name_span) {
                return None;
            }
            for &ordinal in &topology.calls {
                if matches!(input.calls.initialization.call_target(ordinal),
                    Some(ModuleInitializationCallTarget::Direct { declaration: selected, .. } | ModuleInitializationCallTarget::Generic { declaration: selected, .. })
                        if &selected.source == source && selected.range == declaration.name_span)
                { return None; }
            }
        }
        for (&caller, &monomorphic) in &reservations.bodies {
            let input = module_at(caller.0)?;
            let sites = input.calls.function_body(caller.1, caller.2)?;
            if sites.callable_escapes.iter().any(|escape| &escape.source == source && escape.range == declaration.name_span)
                || sites.allocation_length_call_targets.values().any(|part| matches!(part, ResolvedCallTarget::ModuleCallable {
                    source: selected, declaration_span, ..
                } if selected == source && *declaration_span == declaration.name_span))
            { return None; }
            for occurrence in &sites.call_occurrences {
                let site = sites.sites.get(occurrence.site)?;
                let ResolvedCallTarget::ModuleCallable { source: selected, declaration_span, concrete } = &site.target else { continue; };
                if selected != source || *declaration_span != declaration.name_span { continue; }
                let arm = match concrete {
                    ConcreteCallSelection::Declaration => None,
                    ConcreteCallSelection::Overload(selection) => Some(selection.arm_index),
                };
                if arm != target.2 { continue; }
                if !monomorphic || caller == target || user.is_some_and(|previous| previous != caller)
                { return None; }
                user = Some(caller);
                calls.push(occurrence.ordinal);
                let body = bodies.get(&caller)?;
                let call = body.cfg.primary_call_point(occurrence.ordinal)?;
                if target_body(declarations, body.cfg, call) != Some(target) { return None; }
            }
        }
        Some((user?, calls))
    };

    for (&key, origin) in bodies {
        let prove_origin = || {
            let (declaration, producer) = function(key)?;
            if !origin.is_monomorphic || key.2.is_some()
                || !crate::scalar::typecheck::is_module_private_name(&declaration.name)
                || !producer.generic_parameters.is_empty() { return None; }
            let ScalarType::Callable { parameters, outputs } = &producer.signature else { return None; };
            let [returned] = outputs.outputs.as_slice() else { return None; };
            let ScalarType::Struct(structure) = &returned.ty else { return None; };
            if !matches!(parameters.as_slice(), [] | [ScalarType::U8]) || producer.body.unsafe_context { return None; }
            let [ScalarBlockItem::LocalBinding(binding), local_items @ .., ScalarBlockItem::Expression(ScalarExpression::StructLiteral { fields, .. })]
                = producer.body.items.as_slice() else { return None; };
            let [local] = binding.receivers.as_slice() else { return None; };
            let ScalarType::Array { element, length, .. } = &local.ty else { return None; };
            if **element != ScalarType::U8 || *length == 0 || binding.is_allocation
                || !matches!(&binding.value, ScalarExpression::ArrayLiteral { elements, .. }
                    if usize::try_from(*length).ok() == Some(elements.len()) && elements.iter().all(|value| matches!(value, ScalarExpression::Integer { .. })))
            { return None; }
            let sites = origin.sites;
            let mut available = sites.boundary.parameters.iter().map(|formal| {
                (formal.span, (0, u64::from(u8::MAX)))
            }).collect::<HashMap<_, _>>();
            let scalar = |value: &ScalarExpression, ordinal, available: &HashMap<_, _>| fixed_view_scalar_value(
                sites, value, ordinal, available, origin.source, producer.span,
            );
            let same_backing = |backing| sites.structure.checked_types.places.get(&backing) == Some(&local.ty)
                && matches!(sites.prepared_named_place_root(backing), Some(NamedPlaceRootIdentity::Lexical(id))
                    if &id.source == origin.source && id.function_span == producer.span && id.declaration_span == local.name_span);
            let root = block_output(sites, sites.structure.root, local_items.len() + 1)?;
            if sites.structure.checked_types.expressions.get(&root) != Some(&returned.ty) { return None; }
            let mut field_id = None;
            let mut scalar_fields = Vec::new();
            for (slot, field) in fields.iter().enumerate() {
                let occurrence = expression(sites, OccurrenceParent::Expression(root), OccurrenceEdge::AggregateField(slot))?;
                let id = sites.structure.literal_fields.get(&occurrence)?;
                if &id.structure != structure { return None; }
                let field_type = sites.structure.checked_types.expressions.get(&occurrence)?;
                if ordinary_value(field_type) {
                    scalar_fields.push((&field.value, occurrence));
                    continue;
                }
                if !matches!(field_type, ScalarType::RawPointer(inner) if **inner == ScalarType::U8)
                    || field_id.replace(id).is_some() { return None; }
                let ScalarExpression::Block(raw) = &field.value else { return None; };
                let [ScalarBlockItem::Expression(ScalarExpression::RawAddress { place, .. })] = raw.items.as_slice()
                    else { return None; };
                if !raw.unsafe_context { return None; }
                let ScalarPlace::Index { index, .. } = place else { return None; };
                if !matches!(index.as_ref(), ScalarExpression::Integer { value, .. } if value == &0.into()) { return None; }
                let raw_ordinal = block_output(sites, block_child(sites, occurrence)?, 0)?;
                let place = place_edge(sites, OccurrenceParent::Expression(raw_ordinal), OccurrenceEdge::ExpressionPlace)?;
                let backing = place_edge(sites, OccurrenceParent::Place(place), OccurrenceEdge::PlaceBase)?;
                if !same_backing(backing) { return None; }
            }
            let field = field_id?;
            let scalar_domain_is_closed = (|| {
                let root_parent = OccurrenceParent::Block(sites.structure.root);
                for (index, step) in local_items.iter().enumerate() {
                    let item = index + 1;
                    match step {
                        ScalarBlockItem::LocalBinding(binding) => {
                            let [receiver] = binding.receivers.as_slice() else { return None; };
                            if binding.is_allocation || !ordinary_value(&receiver.ty) { return None; }
                            let domain = scalar(&binding.value, expression(sites, root_parent,
                                OccurrenceEdge::BindingRoot { item, output: 0 })?, &available)?;
                            available.insert(receiver.name_span, domain);
                        }
                        ScalarBlockItem::Assignment(assignment) => {
                            let [target] = assignment.targets.as_slice() else { return None; };
                            let ScalarPlace::Index { index, .. } = &target.place else { return None; };
                            let [value] = assignment.values.as_slice() else { return None; };
                            if !matches!(index.as_ref(), ScalarExpression::Integer { value, .. }
                                if value >= &0.into() && value < &(*length).into())
                            { return None; }
                            let place = place_edge(sites, root_parent, OccurrenceEdge::AssignmentDestination { item, destination: 0 })?;
                            if !same_backing(place_edge(sites, OccurrenceParent::Place(place), OccurrenceEdge::PlaceBase)?)
                                || sites.structure.checked_types.places.get(&place) != Some(&ScalarType::U8)
                                { return None; }
                            scalar(value, expression(sites, root_parent,
                                OccurrenceEdge::AssignmentRhs { item, output: 0 })?, &available)?;
                        }
                        _ => return None,
                    }
                }
                for (field, ordinal) in scalar_fields {
                    scalar(field, ordinal, &available)?;
                }
                Some(())
            })().is_some();
            Some((field, local, root.0, &returned.ty, parameters.as_slice(), scalar_domain_is_closed))
        };
        let Some((returned_field, local, record, returned_ty, parameters, scalar_domain_is_closed)) =
            prove_origin() else { continue; };
        if !scalar_domain_is_closed {
            return Err(format!("returned fixed view has no sealed scalar and index domain in {:?}", origin.source));
        }
        let prove_uses = || {
            let (wrapper, forwarded) = incoming(key)?;
            let [forwarded] = forwarded.as_slice() else { return None; };
            let forwarded = *forwarded;
            let (_, wrapper_fn) = function(wrapper)?;
            // A selected concrete overload symbol can be private without
            // changing the public source declaration. The complete typed
            // incoming-use census above must close this exact arm.
            if wrapper.2.is_none() { return None; }
            let wrapper_body = bodies.get(&wrapper)?;
            let wrapper_sites = wrapper_body.sites;
            if !matches!(wrapper_fn.body.items.as_slice(), [ScalarBlockItem::Expression(ScalarExpression::Call { arguments, .. })] if arguments.len() == parameters.len())
                || wrapper_sites.boundary.parameters.len() != parameters.len()
                || !exact_fixed_view_arguments(wrapper_body, wrapper_fn, forwarded, parameters, 0)
                || block_output(wrapper_sites, wrapper_sites.structure.root, 0) != Some(forwarded)
                || wrapper_sites.structure.checked_types.expressions.get(&forwarded) != Some(returned_ty)
            { return None; }
            let (sink, obtains) = incoming(wrapper)?;
            let (_, sink_fn) = function(sink)?;
            let sink_body = bodies.get(&sink)?;
            let sites = sink_body.sites;
            let handles = obtains.len();
            if sites.boundary.parameters.len() != handles.checked_mul(parameters.len())? { return None; }
            let (bindings, outputs) = sink_fn.body.items.split_at_checked(handles)?;
            if sink_fn.body.final_output_values.len() != outputs.len() { return None; }
            let root = OccurrenceParent::Block(sites.structure.root);
            let mut remaining: HashSet<_> = obtains.into_iter().collect();
            if remaining.len() != handles { return None; }
            let mut ordered = Vec::with_capacity(handles);
            let mut identities = HashSet::new();
            for (item, binding) in bindings.iter().enumerate() {
                let ScalarBlockItem::LocalBinding(receiver) = binding else { return None; };
                let [local_result] = receiver.receivers.as_slice() else { return None; };
                let obtain = expression(sites, root, OccurrenceEdge::BindingRoot { item, output: 0 })?;
                if !remaining.remove(&obtain) || &local_result.ty != returned_ty || receiver.is_allocation
                    || !matches!(&receiver.value, ScalarExpression::Call { arguments, .. } if arguments.len() == parameters.len())
                    || !exact_fixed_view_arguments(sink_body, sink_fn, obtain, parameters, item * parameters.len())
                    || !identities.insert(local_result.name_span)
                { return None; }
                ordered.push(obtain);
            }
            let ScalarType::Array { length, .. } = &local.ty else { return None; };
            if !remaining.is_empty() { return None; }
            let checked_member = |value, pointer| {
                let (binding, field) = sites.prepared_lexical_member(value)?;
                (&binding.source == sink_body.source && binding.function_span == sink_fn.span
                    && identities.contains(&binding.declaration_span)
                    && field.structure == returned_field.structure
                    && (field == returned_field) == pointer).then_some(())
            };
            let exact_core_call = |value, operation, result_type| {
                let call = sink_body.cfg.primary_call_point(value)?;
                if !matches!(sink_body.cfg.points.get(call.0)?.kind, CfgPointKind::Call {
                    output: 0, target: ResolvedCallTarget::Core(actual), ..
                } if actual == operation)
                    || sites.structure.checked_types.expressions.get(&value) != Some(&result_type)
                { return None; }
                Some(())
            };
            let raw_byte = ScalarType::RawPointer(Box::new(ScalarType::U8));
            for (ordinal, piece) in outputs.iter().enumerate() {
                let root_output = expression(sites, root,
                    OccurrenceEdge::FinalOutput { item: ordinal + handles, output: ordinal })?;
                let ScalarBlockItem::Expression(value) = piece else { return None; };
                let ScalarExpression::Block(read) = value else {
                    if !sites.structure.checked_types.expressions.get(&root_output).is_some_and(ordinary_value) {
                        return None;
                    }
                    checked_member(root_output, false)?;
                    continue;
                };
                let [ScalarBlockItem::Expression(ScalarExpression::Call { arguments, .. })]
                    = read.items.as_slice() else { return None; };
                if !read.unsafe_context || read.final_output_values.len() != 1 { return None; }
                let read_block = block_child(sites, root_output)?;
                let output = block_output(sites, read_block, 0)?;
                let [address] = arguments.as_slice() else { return None; };
                exact_core_call(output, CoreOperationId::Load, ScalarType::U8)?;
                let view = expression(sites, OccurrenceParent::Expression(output), OccurrenceEdge::CallArgument(0))?;
                let (member, index) = if let ScalarExpression::Call { arguments, .. } = address {
                    let [_, ScalarExpression::Integer { value, .. }] = arguments.as_slice() else { return None; };
                    let index = u64::try_from(value).ok()?;
                    exact_core_call(view, CoreOperationId::Offset, raw_byte.clone())?;
                    let index_expression = expression(sites, OccurrenceParent::Expression(view), OccurrenceEdge::CallArgument(1))?;
                    if !matches!(sites.structure.checked_types.expressions.get(&index_expression), Some(ScalarType::I64)) {
                        return None;
                    }
                    (expression(sites, OccurrenceParent::Expression(view), OccurrenceEdge::CallArgument(0))?, index)
                } else {
                    (view, 0)
                };
                if index >= *length { return None; }
                checked_member(member, true)?;
            }
            Some((wrapper, forwarded, sink, ordered, local.name_span, local.ty.clone()))
        };
        let (wrapper, forwarded, sink, obtains, binding, array) = prove_uses()
            .ok_or_else(|| format!("returned fixed view has no sealed lexical destination in {:?}", origin.source))?;
        if [key, wrapper, sink].into_iter().any(|id| result.bodies.contains_key(&id)) {
            return Err("returned fixed view overlaps another aggregate storage plan".into());
        }
        let origin_plan = result.bodies.entry(key).or_default();
        origin_plan.ordinary_result = true;
        origin_plan.fixed_view_backing = Some(FixedViewBacking::Origin { binding, record, array: array.clone() });
        let wrapper_plan = result.bodies.entry(wrapper).or_default();
        wrapper_plan.ordinary_result = true;
        wrapper_plan.fixed_view_backing = Some(FixedViewBacking::Forward { call: forwarded.0 });
        result.bodies.entry(sink).or_default().fixed_view_sinks =
            obtains.into_iter().map(|obtain| (obtain.0, array.clone())).collect();
    }
    Ok(())
}

#[derive(Debug, Default)]
pub(crate) struct ClosedBody {
    pub(crate) fixed_view_backing: Option<FixedViewBacking>,
    pub(crate) fixed_view_sinks: BTreeMap<usize, ScalarType>,
    pub(crate) fallible_allocation_leaf: bool,
    pub(crate) fallible_allocation_payload: Option<ScalarType>,
    pub(crate) fallible_allocation_relay: bool,
    pub(crate) fallible_relay_allocations: Vec<ByteSpan>,
    pub(crate) ordinary_fallible_allocating_calls: BTreeSet<usize>,
    pub(crate) fallible_allocating_calls: BTreeSet<usize>,
    pub(crate) fallible_allocating_expressions: BTreeSet<usize>,
    pub(crate) ordinary_fallible_allocating_expressions: BTreeSet<usize>,
    pub(crate) ordinary_fallible_inline_roots: HashSet<usize>,
    pub(crate) scalar_descriptor_assignment: Option<(usize, usize, usize)>,
    pub(crate) checked_backing_producer: Option<ClosedCheckedBacking>,
    pub(crate) checked_backing_wrapper: Option<usize>,
    pub(crate) checked_backing_return_leaves: BTreeSet<usize>,
    pub(crate) checked_backing_return_absence: BTreeSet<usize>,
    pub(crate) checked_backing_caller_loan_mode: Option<ScalarReferenceMutability>,
    pub(crate) checked_backing_consumer: Option<(usize, usize)>,
    pub(crate) checked_backing_optional: bool,
    pub(crate) returning: Option<ClosedReturn>,
    mixed_branch_return: Option<Box<MixedBranchReturn>>,
    pub(crate) local_choice_arms: Vec<(usize, usize)>, // source-ordered conditional, leaf count
    pub(crate) local_choice_immediate: Option<(usize, usize)>, // consumer, conditional
    pub(crate) local_choice_bindings: BTreeMap<(usize, usize), usize>, // (block, item) -> conditional
    pub(crate) structured_result_binding: Option<(usize, usize, usize)>, // block, item, conditional
    pub(crate) local_result_arms: BTreeMap<usize, (usize, usize)>, // block -> (allocation item, output)
    pub(crate) named_result_arms: BTreeMap<usize, (usize, usize)>, // block -> (output, producer)
    pub(crate) ordinary_result: bool,
    pub(crate) ordinary_indexed: Option<ClosedIndexedSnapshot>,
    pub(crate) terminal_indexed: Option<Box<[ClosedIndexedSnapshot; 2]>>,
    pub(crate) ordinary_calls: BTreeMap<usize, SourceSpan>,
    pub(crate) calls: BTreeMap<usize, ClosedCall>,
    // Source output order and strictly increasing prepared output occurrence.
    pub(crate) multi_returns: Vec<((usize, usize), usize)>,
    pub(crate) multi_receives: BTreeMap<usize, ClosedMultiReceive>,
    pub(crate) multi_forward: Option<(usize, Vec<usize>)>,
    pub(crate) recommits: BTreeMap<usize, usize>,
    pub(crate) identity_relay: Option<usize>,
    pub(crate) scope_exits: BTreeMap<usize, CfgPointId>,
    pub(crate) releases: BTreeMap<CfgPointId, Vec<ClosedOwnerRelease>>,
    pub(crate) conditional_inputs: BTreeMap<usize, ClosedConditionalInputs>,
    pub(crate) conditional_guard_count: usize,
    pub(crate) deferred_call_inputs: BTreeMap<usize, usize>,
    // Exact source formal slot -> mixed (plain or owning) admission.
    pub(crate) inputs: BTreeMap<usize, bool>,
    // Checked primary call occurrence -> exact destination place occurrence.
    pub(crate) same_array_rebinds: BTreeMap<usize, usize>,
    pub(crate) fresh_array_recommits: BTreeMap<usize, ClosedFreshRecommit>,
    pub(crate) local_array_failure: Option<ClosedLocalArrayRelease>,
    pub(crate) literal_array: Option<ClosedLiteralArray>,
    pub(crate) replacement_extent_observation: Option<usize>,
    pub(crate) observed_rebound_owner: Option<ByteSpan>,
    pub(crate) array_descriptor_return: bool,
    pub(crate) projected_array_return: Option<crate::scalar::control::ClosedProjectedOwner>,
    pub(crate) direct_array_return: Option<crate::scalar::control::projected_extents::ClosedDirectArrayReturn>,
    pub(crate) direct_array_descriptor_arguments: BTreeMap<usize, (ByteSpan, ScalarType)>,
    pub(crate) direct_local_array_moves: BTreeMap<(usize, usize), (usize, ByteSpan, ByteSpan)>,
    pub(crate) direct_local_array_roots: HashSet<ByteSpan>,
    pub(crate) projected_record_return: Option<crate::scalar::control::ClosedProjectedOwner>,
    pub(crate) projected_record_receiver: Option<crate::scalar::control::ClosedProjectedOwner>,
    pub(crate) projected_tree: Option<crate::scalar::control::ClosedProjectedOwner>,
    pub(crate) projected_checked_return: Option<crate::scalar::control::ClosedProjectedOwner>,
    pub(crate) projected_checked_receivers: BTreeMap<usize, CheckedProjectedReceiver>,
    pub(crate) inline_checked_uses: BTreeSet<usize>,
    pub(crate) projected_checked_mutable_receivers: BTreeSet<usize>,
    pub(crate) projected_checked_discards: BTreeMap<usize, bool>,
    pub(crate) projected_checked_immediate_reads: BTreeMap<usize, (usize, bool)>,
    pub(crate) projected_checked_exits: BTreeMap<usize, BTreeMap<usize, usize>>,
    pub(crate) guarded_array_descriptor_leaf: bool,
    pub(crate) guarded_array_descriptor_forward: Option<usize>,
    pub(crate) guarded_array_descriptor_producer_choice: Option<usize>,
    pub(crate) guarded_array_descriptor_choices: BTreeSet<usize>,
    pub(crate) signed_array_descriptor_result: Option<(ScalarTargetLayout, ScalarType)>,
    pub(crate) signed_array_descriptor_calls: HashMap<usize, (ScalarTargetLayout, ScalarType)>,
    pub(crate) signed_array_descriptor_choices: HashMap<usize, (ScalarTargetLayout, ScalarType)>,
    pub(crate) signed_ordinary_array_descriptor_receivers: HashMap<usize, (ScalarTargetLayout, ScalarType)>,
    pub(crate) signed_ordinary_array_descriptor_replacements: HashMap<usize, (ScalarTargetLayout, ScalarType)>,
    pub(crate) widened_join_arms: BTreeMap<usize, ByteSpan>,
    pub(crate) widened_fixed_copies: BTreeMap<(u32, u32), (ByteSpan, u64)>,
    pub(crate) widened_join_replacements: BTreeMap<usize, (usize, CfgPointId, ByteSpan)>,
    pub(crate) widened_join_receivers: BTreeSet<(u32, u32)>,
    pub(crate) widened_rebinds: BTreeMap<usize, ClosedWidenedRebind>,
    pub(crate) private_runtime_access_formal: Option<ByteSpan>,
    pub(crate) private_runtime_read_forward: Option<usize>,
    pub(crate) private_runtime_exclusive_relay: bool,
    pub(crate) private_runtime_reads: HashSet<usize>,
    pub(crate) private_runtime_copy_fields: HashMap<usize, (usize, ScalarStructFieldId)>,
    pub(crate) private_runtime_whole_row_writes: HashSet<usize>,
    pub(crate) private_runtime_copy_writes: HashMap<usize, (usize, ScalarStructFieldId)>,
    pub(crate) private_runtime_copy_child_store: bool,
    pub(crate) private_runtime_copy_borrows: HashMap<usize, (usize, ScalarStructFieldId)>,
    pub(crate) private_runtime_writes: HashSet<usize>,
    pub(crate) private_runtime_access_calls: HashMap<usize, PrivateRuntimePairCall>,
    pub(crate) private_runtime_access_relay_target: Option<BodyKey>,
    pub(crate) private_runtime_portable_calls: HashSet<usize>,
    pub(crate) private_runtime_portable_formal: bool,
    pub(crate) private_runtime_access_owners: HashSet<ByteSpan>,
    pub(crate) private_runtime_phase_owners: BTreeSet<(u32, u32)>,
    pub(crate) borrowed_extent_observer: Option<(usize, ByteSpan)>,
    pub(crate) borrowed_extent_forward: Option<usize>,
    pub(crate) borrowed_extent_call: Option<(usize, ByteSpan, Option<ByteSpan>)>,
    pub(crate) borrowed_current_widened_extents: BTreeMap<usize, ByteSpan>,
    pub(crate) array_descriptor_identity: bool,
    pub(crate) array_descriptor_observer: Option<ByteSpan>,
    pub(crate) array_descriptor_index_observer: bool,
    pub(crate) grouped_owning_extent: Option<ByteSpan>,
    pub(crate) grouped_owning_extent_calls: BTreeMap<usize, ByteSpan>,
    pub(crate) grouped_owning_extent_roots: BTreeSet<(u32, u32)>,
    pub(crate) array_descriptor_forward: Option<usize>,
    // Call occurrence -> its sole exact lexical backing declaration and install.
    pub(crate) fixed_copy_owning_arguments: BTreeMap<usize, u64>,
    pub(crate) widened_owning_receives: BTreeMap<usize, (ByteSpan, ByteSpan, Option<(CfgPointId, usize)>)>,
    pub(crate) widened_owning_roundtrip: Option<(usize, CfgPointId, ByteSpan)>,
    pub(crate) array_descriptor_rebinds: BTreeMap<usize, (ByteSpan, usize)>,
    pub(crate) replacement_index_observation: Option<ClosedReturnedArrayIndex>,
    pub(crate) array_descriptor_calls: BTreeSet<usize>,
    pub(crate) ordinary_array_descriptor_receivers: BTreeMap<usize, ByteSpan>,
    pub(crate) ordinary_array_descriptor_replacements: BTreeSet<usize>,
    // Each exit's owning formals, in ascending declared slot order.
    pub(crate) input_releases: BTreeMap<CfgPointId, Vec<usize>>,
    pub(crate) input_release_guard: Option<usize>,
    pub(crate) input_exhaustive: Option<usize>,
    pub(crate) input_calls: BTreeMap<usize, ClosedInputArguments>,
}

impl ClosedBody {
    fn joined_signed_array_domain(
        &self, paths: &[(CfgPointId, OccurrenceOrdinal)],
    ) -> Option<(ScalarTargetLayout, ScalarType)> {
        let mut receipts = paths.iter().map(|(_, call)| self.signed_array_descriptor_calls.get(&call.0));
        let first = receipts.next()??;
        receipts.all(|receipt| receipt == Some(first)).then(|| first.clone())
    }

    pub(crate) fn multi_return_width(&self) -> usize {
        self.multi_forward.as_ref().map_or(self.multi_returns.len(), |(_, outputs)| outputs.len())
    }

    pub(crate) fn mixed_branch_conditional(&self) -> Option<usize> {
        self.mixed_branch_return.as_ref().map(|plan| plan.shape.conditional.0)
    }

    pub(crate) fn mixed_branch_owner_lane(&self) -> Option<usize> {
        self.mixed_branch_return.as_ref().map(|plan| plan.shape.owner_lane)
    }

    pub(crate) fn mixed_branch_arm(&self, block: usize) -> Option<(usize, usize)> {
        self.mixed_branch_return.as_ref()?.allocations.iter().enumerate()
            .find_map(|(arm, allocation)| (allocation.block.0 == block).then_some((arm, allocation.item)))
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct PrivateRuntimePairCall {
    pub(crate) owner: ByteSpan,
    pub(crate) target: BodyKey,
    pub(crate) inherited: bool,
    pub(crate) projected: bool,
    pub(crate) phase_root: bool,
    pub(crate) portable_birth: Option<(CfgPointId, CfgPointId)>, // exact (call, first borrow)
}

pub(crate) type BodyKey = (usize, usize, Option<usize>);
pub(in crate::scalar) enum DirectArrayDescriptorProducer {
    Local(crate::scalar::control::projected_extents::ClosedDirectArrayReturn),
    Formal(ScalarType),
}

impl DirectArrayDescriptorProducer {
    fn element(&self) -> &ScalarType {
        match self { Self::Local(proof) => &proof.element, Self::Formal(element) => element }
    }
    fn argument_element(&self) -> Option<&ScalarType> {
        match self {
            Self::Local(proof) => proof.owned_formal.as_ref().map(|(_, element)| element),
            Self::Formal(element) => Some(element),
        }
    }
}


#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ClosedInitializerInput {
    Consume(usize),
    Immediate(usize),
    Plain,
}

#[derive(Debug, Default)]
pub(crate) struct ClosedInitializer {
    pub(crate) ordinary_calls: HashMap<usize, (SourceSpan, SourceSpan)>,
    pub(crate) installs: HashMap<ByteSpan, usize>,
    pub(crate) immediate: HashMap<usize, usize>,
    pub(crate) inputs: HashMap<usize, ClosedInitializerInput>,
}

#[derive(Debug, Default)]
pub(crate) struct ClosedAggregates {
    bodies: BTreeMap<BodyKey, ClosedBody>,
    private_runtime_pair_members: Vec<BodyKey>,
    initializers: HashMap<SourceIdentity, ClosedInitializer>,
}

impl ClosedAggregates {
    pub(in crate::scalar) fn install_generic_projected_receivers(
        &mut self, receipts: &[CheckedGenericReceiver], relays: &BTreeMap<BodyKey, BTreeSet<usize>>,
        ordinary_producers: &BTreeMap<BodyKey, crate::scalar::control::ClosedProjectedOwner>,
        reservations: &AggregateReservations,
    ) -> Result<(), String> {
        for (&body, exact) in ordinary_producers {
            if reservations.bodies.get(&body) != Some(&true) {
                return Err("mixed checked cohort lost its monomorphic producer reservation".into());
            }
            let plan = self.bodies.entry(body).or_default();
            if plan.checked_backing_wrapper.is_some() || plan.projected_checked_return.replace(exact.clone()).is_some() {
                return Err("mixed checked cohort lost exclusive authority over its original producer".into());
            }
        }
        for (&body, leaves) in relays {
            let Some(&representative) = leaves.first() else {
                return Err("empty checked generic forwarding boundary".into());
            };
            if reservations.bodies.get(&body) != Some(&true) {
                return Err("generic checked result lacks an exact forwarding reservation".into());
            }
            let plan = self.bodies.entry(body).or_default();
            if plan.projected_checked_return.is_some() { return Err("generic relay cannot be another physical original".into()); }
            let mut committed = leaves.clone();
            if let Some(prior) = plan.checked_backing_wrapper {
                let tree = plan.projected_tree.as_ref()
                    .ok_or("generic checked result overlaps an unproved forwarding authority")?;
                let prior_calls = if plan.checked_backing_return_leaves.is_empty() {
                    BTreeSet::from([prior])
                } else { plan.checked_backing_return_leaves.clone() };
                if prior_calls != tree.forwarded_checked || !leaves.is_disjoint(&prior_calls)
                    || !leaves.is_subset(&tree.forwarded_other_checked)
                { return Err("generic and owning forwarding authorities disagree on exact alternatives".into()); }
                committed.extend(prior_calls);
            } else if !plan.checked_backing_return_leaves.is_empty() {
                return Err("generic checked result found stale forwarding occurrences".into());
            }
            plan.checked_backing_wrapper = Some(representative);
            plan.checked_backing_return_leaves = committed;
        }
        for &(body, ordinal, use_, root, mode) in receipts {
            if reservations.bodies.get(&body) != Some(&true) {
                return Err("generic checked result lacks an exact caller reservation".into());
            }
            let plan = self.bodies.entry(body).or_default();
            if plan.projected_checked_receivers.contains_key(&ordinal)
                || plan.projected_checked_discards.contains_key(&ordinal)
                || plan.projected_checked_immediate_reads.contains_key(&ordinal)
            {
                if same_projected_checked_use(plan, ordinal, use_, root, mode)
                    || !use_.optional() && same_projected_checked_use(plan, ordinal, use_.with_optional(true), root, mode)
                { continue; }
                if !use_.optional() || !same_projected_checked_use(plan, ordinal, use_.with_optional(false), root, mode) {
                    return Err("generic checked caller changed a competing cleanup action".into());
                }
            }
            install_closed_projected_use(plan, ordinal, use_, root, mode);
        }
        Ok(())
    }

    pub(in crate::scalar) fn install_inline_checked_receivers(
        &mut self, project: &ScalarProject, calls: &ProjectCallSiteResults,
        tables: &crate::scalar::anonymous_callable::InlineCheckedCalls,
        references: &ProjectReferenceResults, reservations: &AggregateReservations,
        generic_relays: &BTreeMap<BodyKey, BTreeSet<usize>>,
        actual_concrete_checked: impl Fn(BodyKey, &[ScalarTypeIdentity]) -> bool,
    ) -> Result<(), String> {
        let module_at = |module: usize| {
            let row = project.modules.get(module)?;
            let calls = calls.modules.get(module)?.as_ref().ok()?;
            Some(ModuleInput { source: &row.source, items: &row.items, structs: &row.structs, calls })
        };
        let mut forward_uses = None;
        let mut receivers = Vec::new();
        let mut named_relays = BTreeMap::new();
        let mut relay_absence = BTreeMap::new();
        let mut caller_loan_relays = BTreeMap::<BodyKey, (ScalarReferenceMutability, BTreeSet<usize>)>::new();
        let mut named_sources = BTreeMap::new();
        let composed_sources: BTreeSet<_> = self.bodies.iter().filter_map(|(&body, plan)|
            (plan.projected_checked_return.is_some() && plan.projected_tree.as_ref().is_some_and(|tree|
                !tree.formal_trees.is_empty() && (tree.returning.as_ref().is_some_and(|result| result.checked_reference)
                    || tree.checked_indexed_alternatives.is_some()))).then_some(body)).collect();
        let mut mixed_named_forwards = BTreeMap::<BodyKey, Option<MixedNamedForward>>::new();
        let mut realized_named_forwards = BTreeSet::new();
        let mut receiver_indices = BTreeMap::new();
        let mut receiver_aliases = BTreeMap::new();
        let mut candidate_mixed = BTreeMap::new();
        let mut required_mixed = BTreeSet::new();
        let mut realized_mixed = BTreeSet::new();
        for (&(module, item, arm), uses) in tables {
            let body = (module, item, arm);
            if reservations.bodies.get(&body) != Some(&true) { continue; }
            let exact = references.function_result(module, item, arm).ok_or("missing inline checked reference analysis")?;
            let sites = calls.function_body(module, item, arm).ok_or("missing inline checked call census")?;
            let caller = Body { facts: Some(&exact.aggregate), cfg: &exact.cfg, sites,
                source: &project.modules[module].source, is_monomorphic: true, supports_input_result: false };
            let index = if uses.calls.len() > 1 {
                Some(CheckedReceiverUseIndex::build(&caller, uses.calls.keys().copied().map(OccurrenceOrdinal))
                    .ok_or("inline checked table lacks a complete receiver census")?)
            } else { None };
            let alias_rows = std::cell::OnceCell::new();
            let plan = self.bodies.entry(body).or_default();
            let mut forwarded = BTreeSet::new();
            for (&ordinal, origins) in &uses.calls {
                if forwarded.contains(&ordinal) {
                    if !plan.inline_checked_uses.insert(ordinal) { return Err("duplicate inline checked forwarding occurrence".into()); }
                    continue;
                }
                let occurrence = OccurrenceOrdinal(ordinal);
                let point = caller.cfg.primary_call_point(occurrence).ok_or("missing inline checked call point")?;
                if !matches!(&caller.cfg.points[point.0].kind, CfgPointKind::Call {
                    target: ResolvedCallTarget::LocalCallable(_), output: 0, ..
                }) {
                    return Err("inline checked result changed its resolved callable occurrence".into());
                }
                let mode = origins.iter().find_map(|origin| match origin {
                    ReferenceOrigin::Fresh { loan, .. } => Some(loan.mode),
                    _ => None,
                }).ok_or("inline checked result has no exact owned output mode")?;
                let optional = origins.iter().any(|origin| matches!(origin, ReferenceOrigin::Null { .. }));
                if let Some((receipt, _)) = exact_checked_projected_receiver_uses(&caller, occurrence, point, index.as_ref(), Some(&alias_rows), true, mode) {
                    if receipt.1 != optional || plan.projected_checked_receivers.insert(ordinal, receipt).is_some() {
                        return Err("inline checked result changed its caller receipt".into());
                    }
                    if mode == ScalarReferenceMutability::Mutable {
                        plan.projected_checked_mutable_receivers.insert(ordinal);
                    }
                    if receipt.0.0 != caller.sites.structure.root.0 {
                        plan.projected_checked_exits.entry(receipt.0.0).or_default().insert(receipt.0.1, ordinal);
                    }
                } else if checked_projected_result_discard(&caller, occurrence, point, index.as_ref(), mode) == Some(optional) {
                    if plan.projected_checked_discards.insert(ordinal, optional).is_some() {
                        return Err("duplicate inline checked receipt at discarded occurrence".into());
                    }
                } else if let Some((place, inferred)) = checked_projected_immediate_read(&caller, occurrence, point, index.as_ref(), mode) {
                    if inferred != optional || plan.projected_checked_immediate_reads.insert(ordinal, (place, optional)).is_some() {
                        return Err("inline checked result changed its immediate read receipt".into());
                    }
                } else {
                    if forward_uses.is_none() {
                        let declarations: HashMap<_, _> = project.modules.iter().enumerate().flat_map(|(module, row)|
                            row.items.iter().enumerate().filter_map(move |(item, entry)| match entry {
                                ScalarItem::Function(function) => Some(((&row.source, function.name_span), (module, item))),
                                _ => None,
                            })).collect();
                        let census = CheckedBackingUseCensus::collect(reservations, &module_at, &declarations,
                            reservations.modules.iter().filter_map(|&module| calls.modules.get(module)?.as_ref().ok().map(|row| &row.initialization)))?;
                        forward_uses = Some((declarations, census));
                    }
                    let (declarations, census) = forward_uses.as_ref().expect("authored inline forwarding census");
                    let (selected, absent, borrowed) = if lexical_checked_forward_terminal(&caller, occurrence, point, mode, optional, Some(project)).is_some() {
                        (BTreeSet::from([ordinal]), BTreeSet::new(), BTreeSet::new())
                    } else {
                        candidate_mixed.entry((body, mode == ScalarReferenceMutability::Mutable))
                            .or_insert_with(|| exact_inline_conditional_return_leaves(
                                &caller, body, uses, project, references, declarations, mode))
                            .as_ref().filter(|(leaves, _, _)| leaves.contains(&ordinal)).cloned()
                            .ok_or("inline checked result lacks an exact single leaf on every return")?
                    };
                    for &branch in selected.iter().filter(|branch| !uses.calls.contains_key(branch)) {
                        let point = caller.cfg.primary_call_point(OccurrenceOrdinal(branch))
                            .ok_or("missing typed direct branch of an inline return")?;
                        let producer = target_body(declarations, caller.cfg, point)
                            .filter(|target| *target != body)
                            .ok_or("inline return changed its direct producer")?;
                        if let CfgPointKind::Call { expression: ScalarExpression::Call { type_arguments, .. }, .. } =
                            &caller.cfg.points[point.0].kind {
                            if !type_arguments.is_empty() {
                                let actual = type_arguments.iter().map(|argument| scalar_type_identity(&argument.ty)).collect::<Vec<_>>();
                                if generic_relays.get(&body).is_none_or(|calls| !calls.contains(&branch))
                                    || !actual_concrete_checked(producer, &actual)
                                { return Err("mixed checked return has no exact committed instance at this call".into()); }
                                continue;
                            }
                        }
                        // Close both directions: every selected named output
                        // must reach a physical original and every authorized
                        // ABI change must include all observed callers.
                        let mut pending = vec![producer];
                        while let Some(producer) = pending.pop() {
                            if named_sources.contains_key(&producer) || !realized_named_forwards.insert(producer) { continue; }
                            if producer == body { return Err("mixed return recurses through its own named branch".into()); }
                            if census.opaque || census.excluded.contains(&(producer.0, producer.1))
                                || census.exact_external_uses.contains(&producer)
                            { return Err("mixed checked return would change an unclosed producer ABI".into()); }
                            let input = module_at(producer.0).ok_or("missing direct checked producer module")?;
                            let ScalarItem::Function(declared) = input.items.get(producer.1)
                                .ok_or("missing declared checked producer")?
                                else { return Err("invalid declared checked producer".into()); };
                            let authored = producer.2.map_or(Some(declared), |arm| declared.overload_arms.get(arm))
                                .ok_or("missing exact checked producer arm")?;
                            if authored.body.unsafe_context || !authored.generic_parameters.is_empty()
                                || !crate::scalar::typecheck::is_module_private_name(&declared.name)
                            { return Err("direct branch does not have a closed checked producer".into()); }
                            let source_sites = input.calls.function_body(producer.1, producer.2)
                                .ok_or("missing typed direct checked producer")?;
                            let composed = composed_sources.contains(&producer);
                            if source_sites.has_declared_unsafe_calls()
                                || !composed && !source_sites.boundary.parameters.iter().all(|formal| passive_checked_relay_argument(project, &formal.ty))
                            { return Err("direct branch cannot change another checked producer ABI".into()); }
                            let [RootOutputType { output: 0, ty: ScalarType::CheckedReference { inner, mutability } }] =
                                source_sites.boundary.root_outputs.as_slice()
                                else { return Err("direct branch has no exact checked result".into()); };
                            if *mutability != mode || !ordinary_value(inner) {
                                return Err("direct and inline checked branches disagree on result mode".into());
                            }
                            let root = source_sites.structure.blocks.get(source_sites.structure.root.0)
                                .ok_or("missing exact direct producer root")?;
                            let mut outputs = root.final_outputs();
                            let returned = outputs.next().filter(|slot| slot.output == 0)
                                .ok_or("missing actual direct checked result")?;
                            if outputs.next().is_some() { return Err("multiple direct checked return outputs".into()); }
                            let query = references.projected_array_extents(producer.0, producer.1, producer.2)
                                .ok_or("missing direct checked return flow")?;
                            let proven = if composed { None } else if let Some((_, _, _, field)) = query.checked_returned_backing(returned.expression) {
                                crate::scalar::static_calls::projected_fields(project, field)
                                    .and_then(|lanes| query.closed_checked_returned_owner(&lanes, returned.expression))
                            } else {
                                query.closed_indexed_checked_alternatives_for_mode(project, returned.expression, inner, mode)
                            };
                            if composed {
                                if mixed_named_forwards.get(&producer).is_some_and(Option::is_some) {
                                    return Err("composed input receipt cannot also forward another backing".into());
                                }
                            } else if let Some(proven) = proven {
                                if mixed_named_forwards.get(&producer).is_some_and(Option::is_some) {
                                    return Err("mixed checked declaration is both producer and forwarding arm".into());
                                }
                                named_sources.insert(producer, proven);
                            } else {
                                let exact = references.function_result(producer.0, producer.1, producer.2)
                                    .ok_or("missing checked relay flow")?;
                                let intermediate = Body { facts: Some(&exact.aggregate), cfg: &exact.cfg, sites: source_sites,
                                    source: input.source, is_monomorphic: true, supports_input_result: false };
                                let edges = mixed_named_forwards.entry(producer).or_insert_with(||
                                    exact_mixed_named_forward_edges(&intermediate, producer, project, references, declarations, mode))
                                    .as_ref().ok_or("mixed direct branch did not prove its physical original backing")?;
                                pending.extend(edges.calls.values().copied());
                            }
                            let target = producer;
                            let incoming = census.consumers.get(&target)
                                .filter(|incoming| !incoming.is_empty()).ok_or("unobserved mixed checked producer or relay")?;
                            for &CheckedBackingUse { body: other, occurrence, closed } in incoming {
                                if !closed { return Err("mixed direct producer has an unclosed caller".into()); }
                                if other == body && selected.contains(&occurrence.0) { continue; }
                                let input = module_at(other.0).ok_or("missing sibling checked receiver module")?;
                                let sites = input.calls.function_body(other.1, other.2)
                                    .ok_or("missing typed sibling checked receiver")?;
                                let exact = references.function_result(other.0, other.1, other.2)
                                    .ok_or("missing sibling checked receiver flow")?;
                                let sibling = Body { facts: Some(&exact.aggregate), cfg: &exact.cfg, sites,
                                    source: input.source, is_monomorphic: true, supports_input_result: false };
                                let actual = sibling.cfg.primary_call_point(occurrence)
                                    .filter(|&actual| target_body(declarations, sibling.cfg, actual) == Some(target))
                                    .ok_or("sibling no longer names the direct producer at this occurrence")?;
                                let index = if sites.call_occurrences.len() > 1 {
                                    receiver_indices.entry(other).or_insert_with(|| selected_receiver_index(&sibling)).as_ref()
                                } else { None };
                                let aliases = receiver_aliases.entry(other).or_insert_with(std::cell::OnceCell::new);
                                if let Some(use_) = classify_closed_projected_use(&sibling, occurrence, actual, index, aliases, mode) {
                                    let (_, nullable) = checked_projected_call_origins(&sibling, actual, mode)
                                        .ok_or("sibling no longer receives the same projected original")?;
                                    if nullable && !use_.optional() { return Err("sibling lost its actual nullable original".into()); }
                                    receivers.push((other, occurrence.0, use_.with_optional(nullable), sites.structure.root.0, mode));
                                    continue;
                                }
                                if let Some(other_inline) = tables.get(&other)
                                    .filter(|_| reservations.bodies.get(&other) == Some(&true)) {
                                    let protocol = candidate_mixed.entry((other, mode == ScalarReferenceMutability::Mutable))
                                        .or_insert_with(|| exact_inline_conditional_return_leaves(
                                            &sibling, other, other_inline, project, references, declarations, mode)
                                            .filter(|(leaves, _, _)| leaves.iter().any(|leaf| other_inline.calls.contains_key(leaf))));
                                    if protocol.as_ref().is_some_and(|(leaves, _, _)| leaves.contains(&occurrence.0)) {
                                        required_mixed.insert((other, occurrence.0));
                                        continue;
                                    }
                                }
                                let ScalarItem::Function(wrapper) = input.items.get(other.1)
                                    .ok_or("missing declared sibling relay")?
                                    else { return Err("invalid declared sibling relay".into()); };
                                let authored = other.2.map_or(Some(wrapper), |arm| wrapper.overload_arms.get(arm))
                                    .ok_or("missing exact sibling relay arm")?;
                                if other == body || authored.body.unsafe_context || !authored.generic_parameters.is_empty()
                                    || !crate::scalar::typecheck::is_module_private_name(&wrapper.name)
                                { return Err("another caller would escape the selected direct original".into()); }
                                let edges = mixed_named_forwards.entry(other).or_insert_with(||
                                    exact_mixed_named_forward_edges(&sibling, other, project, references, declarations, mode));
                                if edges.as_ref().and_then(|edges| edges.calls.get(&occurrence.0)) != Some(&target) {
                                    return Err("sibling relay did not forward this exact output occurrence".into());
                                }
                                pending.push(other);
                            }
                        }
                    }
                    let optional = selected.iter().try_fold(!absent.is_empty(), |nullable, &ordinal| {
                        if plan.inline_checked_uses.contains(&ordinal) { return None; }
                        let point = caller.cfg.primary_call_point(OccurrenceOrdinal(ordinal))?;
                        let (_, may_be_null) = checked_projected_call_origins(&caller, point, mode)?;
                        Some(nullable || may_be_null)
                    }).ok_or("inline conditional result changed its original or shared an already consumed call")?;
                    let Some(ScalarItem::Function(declaration)) = project.modules[module].items.get(item)
                        else { return Err("missing declared enclosing inline callable".into()); };
                    let authored = match arm {
                        Some(arm) => declaration.overload_arms.get(arm),
                        None => Some(declaration),
                    }.ok_or("missing exact enclosing inline callable arm")?;
                    if let Some(prior) = plan.checked_backing_wrapper {
                        let prior_calls = if plan.checked_backing_return_leaves.is_empty() {
                            BTreeSet::from([prior])
                        } else { plan.checked_backing_return_leaves.clone() };
                        if prior_calls.iter().any(|call| !selected.contains(call) || uses.calls.contains_key(call)) {
                            return Err("mixed checked output changed a prior named forwarding occurrence".into());
                        }
                        if let Some(tree) = plan.projected_tree.as_ref() {
                            let expected = tree.forwarded_checked.iter()
                                .chain(generic_relays.get(&body).into_iter().flatten()).copied().collect::<BTreeSet<_>>();
                            if expected != prior_calls
                                || tree.forwarded_checked.iter().any(|call| !tree.tree_handoffs.contains_key(call))
                                || selected.iter().any(|call| tree.tree_handoffs.contains_key(call) && !tree.forwarded_checked.contains(call))
                                || !tree.forwarded_checked.union(&tree.forwarded_other_checked).eq(selected.iter())
                            { return Err("mixed forward changed its exact prior owning handoff occurrences".into()); }
                        } else if generic_relays.get(&body) != Some(&prior_calls) {
                            return Err("inline result overlaps an unverified named checked backing wrapper".into());
                        }
                    }
                    if authored.body.unsafe_context
                        || !crate::scalar::typecheck::is_module_private_name(&declaration.name)
                        || plan.projected_checked_return.is_some()
                        || plan.checked_backing_producer.is_some()
                    { return Err("inline checked result lacks a sealed exact receiver or return".into()); }
                    let mut pending = vec![body];
                    let mut visited = BTreeSet::from([body]);
                    while let Some(target) = pending.pop() {
                        let actual_borrows = if target == body {
                            borrowed.clone()
                        } else { caller_loan_relays.get(&target).map(|(_, inputs)| inputs.clone()).unwrap_or_default() };
                        if census.opaque || census.excluded.contains(&(target.0, target.1)) || census.exact_external_uses.contains(&target) {
                            return Err("inline checked result would escape an unclosed callable boundary".into());
                        }
                        let users = census.consumers.get(&target).filter(|users| !users.is_empty())
                            .ok_or("inline checked forwarding has no exact caller receipts")?;
                        for &CheckedBackingUse { body: user, occurrence, closed } in users {
                            if !closed || user == body || user == target {
                                return Err("unsealed caller of a returned inline allocation".into());
                            }
                            let input = module_at(user.0).ok_or("missing caller module for returned inline allocation")?;
                            let sites = input.calls.function_body(user.1, user.2).ok_or("missing typed caller of returned inline allocation")?;
                            let exact = references.function_result(user.0, user.1, user.2)
                                .ok_or("missing caller reference flow for returned inline allocation")?;
                            let caller = Body { facts: Some(&exact.aggregate), cfg: &exact.cfg, sites,
                                source: input.source, is_monomorphic: true, supports_input_result: false };
                            let point = caller.cfg.primary_call_point(occurrence)
                                .filter(|&point| target_body(declarations, caller.cfg, point) == Some(target))
                                .ok_or("caller no longer targets the exact returned inline allocation")?;
                            let index = if sites.call_occurrences.len() > 1 {
                                receiver_indices.entry(user).or_insert_with(|| selected_receiver_index(&caller)).as_ref()
                            } else { None };
                            let aliases = receiver_aliases.entry(user).or_insert_with(std::cell::OnceCell::new);
                            let use_ = classify_closed_projected_use_with_caller_loans(&caller, occurrence, point,
                                index, aliases, mode, &actual_borrows);
                            if let Some(use_) = use_ {
                                if optional && !use_.optional() { return Err("caller lost its actual optional inline allocation".into()); }
                                receivers.push((user, occurrence.0, use_.with_optional(optional), sites.structure.root.0, mode));
                                continue;
                            }
                            let Some(ScalarItem::Function(wrapper)) = input.items.get(user.1)
                                else { return Err("missing declared relay of returned inline allocation".into()); };
                            let authored = match user.2 { Some(arm) => wrapper.overload_arms.get(arm), None => Some(wrapper) }
                                .ok_or("missing exact relay arm of returned inline allocation")?;
                            if !crate::scalar::typecheck::is_module_private_name(&wrapper.name) || authored.body.unsafe_context {
                                return Err("unsealed caller use of a returned inline allocation".into());
                            }
                            if actual_borrows.is_empty() {
                                closed_checked_projected_forward(&caller, occurrence, target, declarations, mode, Some(project))
                                    .ok_or("unsealed named forwarding of a returned inline allocation")?;
                            } else {
                                let (reexports, absent) = exact_caller_loan_forward(&caller, occurrence, point, mode, project, &actual_borrows, references, user)
                                    .ok_or("forwarding changed the caller-owned portion of its exact checked result")?;
                                relay_absence.insert(user, absent);
                                if caller_loan_relays.insert(user, (mode, reexports.clone())).is_some_and(|(prior_mode, prior)| prior_mode != mode || prior != reexports) {
                                    return Err("forwarding of a mixed allocation would switch its caller loan".into());
                                }
                            }
                            if named_relays.insert(user, occurrence.0).is_some_and(|prior| prior != occurrence.0) {
                                return Err("conflicting lexical forwarding for a returned inline allocation".into());
                            }
                            if visited.insert(user) { pending.push(user); }
                        }
                    }
                    realized_mixed.extend(selected.iter().filter(|leaf| !uses.calls.contains_key(leaf))
                        .map(|&leaf| (body, leaf)));
                    plan.checked_backing_wrapper = selected.first().copied();
                    if selected.len() > 1 { plan.checked_backing_return_leaves = selected.clone(); }
                    plan.checked_backing_return_absence = absent;
                    plan.checked_backing_caller_loan_mode = (!borrowed.is_empty()).then_some(mode);
                    forwarded = selected;
                }
                if !plan.inline_checked_uses.insert(ordinal) { return Err("duplicate inline checked call occurrence".into()); }
            }
        }
        if !required_mixed.is_subset(&realized_mixed) {
            return Err("another mixed caller did not seal the promised exact backing".into());
        }
        let mut reversed = BTreeMap::<BodyKey, Vec<BodyKey>>::new();
        let mut grounded = named_sources.keys().chain(composed_sources.iter()).copied().collect::<BTreeSet<_>>();
        for (&body, edges) in &mixed_named_forwards {
            let Some(edges) = edges else { continue; };
            if !realized_named_forwards.contains(&body) { return Err("named mixed forward was not realized".into()); }
            for &target in edges.calls.values() { reversed.entry(target).or_default().push(body); }
        }
        let mut pending = grounded.iter().copied().collect::<Vec<_>>();
        while let Some(target) = pending.pop() {
            for body in reversed.remove(&target).into_iter().flatten() {
                if grounded.insert(body) { pending.push(body); }
            }
        }
        for (body, edges) in mixed_named_forwards {
            let Some(edges) = edges else { continue; };
            if !grounded.contains(&body) { return Err("named mixed return has no physical original".into()); }
            if named_relays.remove(&body).is_some_and(|occurrence| edges.calls.len() != 1 || !edges.calls.contains_key(&occurrence) || !edges.absent.is_empty()) {
                return Err("competing named mixed and inline forwarding outputs".into());
            }
            let plan = self.bodies.entry(body).or_default();
            if plan.checked_backing_wrapper.is_some() || plan.projected_checked_return.is_some() || plan.checked_backing_producer.is_some() {
                return Err("mixed named relay already has another backing protocol".into());
            }
            plan.checked_backing_wrapper = edges.calls.first_key_value().map(|(&ordinal, _)| ordinal);
            if edges.calls.len() > 1 { plan.checked_backing_return_leaves = edges.calls.into_keys().collect(); }
            plan.checked_backing_return_absence = edges.absent;
        }
        for (body, source) in named_sources {
            let plan = self.bodies.entry(body).or_default();
            if plan.checked_backing_wrapper.is_some() || plan.checked_backing_producer.is_some()
                || plan.projected_checked_return.replace(source).is_some()
            { return Err("mixed direct producer already has another checked backing protocol".into()); }
        }
        for (body, ordinal) in named_relays {
            let plan = self.bodies.entry(body).or_default();
            if plan.checked_backing_wrapper.is_some() || plan.projected_checked_return.is_some() || plan.checked_backing_producer.is_some() {
                return Err("called relay already has another checked backing protocol".into());
            }
            plan.checked_backing_wrapper = Some(ordinal);
            plan.checked_backing_return_absence = relay_absence.remove(&body).unwrap_or_default();
            plan.checked_backing_caller_loan_mode = caller_loan_relays.get(&body).map(|(mode, _)| *mode);
        }
        for (body, ordinal, use_, root, mode) in receivers {
            let plan = self.bodies.entry(body).or_default();
            if plan.projected_checked_receivers.contains_key(&ordinal)
                || plan.projected_checked_discards.contains_key(&ordinal)
                || plan.projected_checked_immediate_reads.contains_key(&ordinal)
            {
                if same_projected_checked_use(plan, ordinal, use_, root, mode) { continue; }
                if !use_.optional() || !same_projected_checked_use(plan, ordinal, use_.with_optional(false), root, mode) {
                    return Err("duplicate ordinary receiver changed its exact generated cleanup action".into());
                }
                // The additional authored alternative can be absent even
                // when the prior independent physical producer is not.
            }
            install_closed_projected_use(plan, ordinal, use_, root, mode);
        }
        Ok(())
    }

    pub(crate) fn initializer(&self, source: &SourceIdentity) -> Option<&ClosedInitializer> {
        self.initializers.get(source)
    }

    pub(crate) fn body(
        &self,
        module: usize,
        item: usize,
        arm: Option<usize>,
    ) -> Option<&ClosedBody> {
        self.bodies.get(&(module, item, arm))
    }
}

#[derive(Default)]
pub(crate) struct AggregateReservations<'a> {
    pub(crate) snapshot_struct: Option<&'a dyn Fn(&ScalarStructId) -> Option<&'a ScalarStruct>>,
    pub(crate) bodies: BTreeMap<BodyKey, bool>,
    pub(crate) generic_runtime_writers: BTreeSet<BodyKey>,
    pub(crate) checked_access: bool,
    pub(crate) target_layout: Option<ScalarTargetLayout>,
    pub(crate) modules: Vec<usize>,
}

#[derive(Default)]
pub(in crate::scalar) struct InstalledAggregateFacts(BTreeMap<(usize, Option<usize>), AggregateFlowResult>);

impl InstalledAggregateFacts {
    pub(super) fn insert(&mut self, key: (usize, Option<usize>), facts: AggregateFlowResult) {
        self.0.insert(key, facts);
    }
}

struct StructuredOwnerReturn {
    local: BTreeMap<usize, (usize, OccurrenceOrdinal)>,
    named: BTreeMap<CfgPointId, (BlockOrdinal, OccurrenceOrdinal)>,
    output: OccurrenceOrdinal,
    binding: Option<(BlockOrdinal, usize, OccurrenceOrdinal)>,
    leaves: BTreeSet<CfgPointId>,
    complete: bool,
}

impl StructuredOwnerReturn {
    fn has_owning_leaf(&self) -> bool {
        !self.leaves.is_empty() || !self.local.is_empty()
    }
}

// Common call arities stay on the stack; wider typed signatures use
// precisely sized storage rather than selecting a different proof.
enum CallArgumentPoints {
    Inline { points: [CfgPointId; 4], len: usize },
    Heap(Vec<CfgPointId>),
}

impl CallArgumentPoints {
    fn for_arity(arity: usize) -> Self {
        if arity <= 4 { Self::Inline { points: [CfgPointId(0); 4], len: 0 } }
        else { Self::Heap(Vec::with_capacity(arity)) }
    }

    fn push(&mut self, point: CfgPointId) {
        match self {
            Self::Inline { points, len } => {
                points[*len] = point;
                *len += 1;
            }
            Self::Heap(points) => points.push(point),
        }
    }

    fn as_slice(&self) -> &[CfgPointId] {
        match self {
            Self::Inline { points, len } => &points[..*len],
            Self::Heap(points) => points,
        }
    }
}

pub(super) struct MultiFormalForwardShape {
    call: CfgPointId,
    // Exact whole move -> (source formal slot, destination call slot).
    lanes: BTreeMap<CfgPointId, (usize, usize)>,
}

pub(super) fn exact_multi_formal_forward(
    points: &[ReferenceFlowPoint], sites: &FunctionCallSites, facts: &AggregateFlowFacts,
) -> Option<Box<MultiFormalForwardShape>> {
    if facts.formals.len() < 2
        || !facts.raw_formals.is_empty() || !ordinary_formal_outputs(&sites.boundary.root_outputs)
        || facts.input_moves.len() != 1
    {
        return None;
    }
    let [item] = sites.structure.blocks.get(sites.structure.root.0)?.items.as_slice() else { return None };
    let BlockItemKind::FinalOutput(output) = &item.kind else { return None };
    let (&call, &(ordinal, ref moves)) = facts.input_moves.first_key_value()?;
    if output.output != 0 || output.expression != ordinal || moves.len() != facts.formals.len() {
        return None;
    }
    let call_point = points.get(call.0)?;
    let CfgPointKind::Call { argument_points, .. } = &call_point.kind else { return None };
    let signature = sites.checked_call_signatures.get(&ordinal)?;
    if sites.declared_unsafe_calls.contains(&ordinal.0)
        || signature.outputs.outputs.len() != 1
        || &signature.outputs.outputs[0].ty != &sites.boundary.root_outputs.first()?.ty
    {
        return None;
    }
    let next = |id| linear_successor(points, id).and_then(|next| points.get(next.0));
    let mut point = points.get(argument_points.first()?.0)?;
    let mut heads = CallArgumentPoints::for_arity(signature.parameters.len());
    let mut lanes = BTreeMap::new();
    let mut remaining = HashMap::with_capacity(facts.formals.len());
    for (&formal, binding) in &facts.formals {
        if remaining.insert(binding, formal).is_some() { return None; }
    }
    for (slot, parameter) in signature.parameters.iter().enumerate() {
        let plain = exact_call_argument_head(sites, ordinal, slot, parameter, point, call_point.scope)?;
        heads.push(point.id);
        if let Some(&ArgumentProvenance::WholeMove(expected)) = moves.get(&slot) {
            let Some(PlainNameIdentity::Lexical(holder)) = plain else { return None };
            let formal = remaining.remove(holder)?;
            let declared = sites.boundary.parameters.get(formal)?;
            let moved = next(point.id)?;
            if declared.ty != *parameter || moved.id != expected
                || !exact_call_argument_move(point, moved, holder, parameter)
            {
                return None;
            }
            if lanes.insert(moved.id, (formal, slot)).is_some() { return None; }
            point = next(moved.id)?;
        } else {
            if moves.contains_key(&slot) || !exact_pure_call_companion(&point.kind, plain) || !ordinary_value(parameter) {
                return None;
            }
            point = next(point.id)?;
        }
    }
    if point.id != call || !remaining.is_empty()
        || !exact_direct_call(point, heads.as_slice())
        || !matches!(&next(call)?.kind, CfgPointKind::ReturnOutput { output: 0, value_point, checked: false } if *value_point == call)
    {
        return None;
    }
    Some(Box::new(MultiFormalForwardShape { call, lanes }))
}

fn exact_call_argument_head<'a>(
    sites: &'a FunctionCallSites, ordinal: OccurrenceOrdinal, slot: usize,
    parameter: &ScalarType, point: &ReferenceFlowPoint, scope: ReferenceScopeId,
) -> Option<Option<&'a PlainNameIdentity>> {
    let OccurrenceNode::Expression(argument) = *sites.structure.edges.get(&(
        OccurrenceParent::Expression(ordinal), OccurrenceEdge::CallArgument(slot),
    ))? else { return None };
    let span = sites.occurrences.get(argument.0)?.span;
    (point.scope == scope && point.source_span.range == span
        && sites.structure.checked_types.expressions.get(&argument) == Some(parameter))
        .then(|| sites.prepared_plain_name(argument))
}

fn exact_call_argument_move(
    read: &ReferenceFlowPoint, moved: &ReferenceFlowPoint,
    holder: &ReferenceBindingId, parameter: &ScalarType,
) -> bool {
    moved.scope == read.scope && moved.source_span == read.source_span
        && matches!(&read.kind, CfgPointKind::Read { binding } if binding == holder)
        && matches!(&moved.kind, CfgPointKind::Move { owner, place, ty }
            if owner == holder && &place.binding == holder && place.projections.is_empty() && ty == parameter)
}

fn exact_pure_call_companion(kind: &CfgPointKind, plain: Option<&PlainNameIdentity>) -> bool {
    match (kind, plain) {
        (CfgPointKind::Read { binding }, Some(PlainNameIdentity::Lexical(expected))) => binding == expected,
        (CfgPointKind::Evaluate(ScalarExpression::Boolean { .. } | ScalarExpression::Char { .. }
            | ScalarExpression::Integer { .. } | ScalarExpression::Float { .. }), None) => true,
        _ => false,
    }
}

fn exact_direct_call(point: &ReferenceFlowPoint, heads: &[CfgPointId]) -> bool {
    matches!(&point.kind, CfgPointKind::Call { output: 0, target: ResolvedCallTarget::ModuleCallable {
        concrete: ConcreteCallSelection::Declaration, .. }, argument_points: actual, .. }
        if actual.as_slice() == heads)
}

pub(super) fn exact_owning_call_arguments<'a>(
    points: &'a [ReferenceFlowPoint], first: &'a ReferenceFlowPoint, scope: ReferenceScopeId,
    sites: &FunctionCallSites, ordinal: OccurrenceOrdinal, parameters: &[ScalarType],
    holder: &ReferenceBindingId, holder_type: &ScalarType,
) -> Option<(&'a ReferenceFlowPoint, usize, CfgPointId)> {
    let (call, Some((slot, moved))) = exact_ordered_call_arguments(
        points, first, scope, sites, ordinal, parameters, Some((holder, holder_type)),
    )? else { return None };
    Some((call, slot, moved))
}

fn exact_ordered_call_arguments<'a>(
    points: &'a [ReferenceFlowPoint], first: &'a ReferenceFlowPoint, scope: ReferenceScopeId,
    sites: &FunctionCallSites, ordinal: OccurrenceOrdinal, parameters: &[ScalarType],
    owner: Option<(&ReferenceBindingId, &ScalarType)>,
) -> Option<(&'a ReferenceFlowPoint, Option<(usize, CfgPointId)>)> {
    let next = |id| linear_successor(points, id).and_then(|next| points.get(next.0));
    if sites.declared_unsafe_calls.contains(&ordinal.0) {
        return None;
    }
    let mut argument_points = CallArgumentPoints::for_arity(parameters.len());
    let mut owned = None;
    let mut consumer = first;
    for (slot, parameter) in parameters.iter().enumerate() {
        let plain = exact_call_argument_head(sites, ordinal, slot, parameter, consumer, scope)?;
        argument_points.push(consumer.id);
        if let Some((holder, _)) = owner.filter(|(_, holder_type)| parameter == *holder_type) {
            let moved = next(consumer.id)?;
            if owned.is_some()
                || !matches!(plain, Some(PlainNameIdentity::Lexical(binding)) if binding == holder)
                || !exact_call_argument_move(consumer, moved, holder, parameter)
            { return None; }
            owned = Some((slot, moved.id));
            consumer = next(moved.id)?;
        } else {
            if !ordinary_value(parameter) || !exact_pure_call_companion(&consumer.kind, plain)
                || matches!(plain, Some(PlainNameIdentity::Lexical(binding))
                    if owner.is_some_and(|(holder, _)| binding == holder))
            { return None; }
            consumer = next(consumer.id)?;
        }
    }
    if !exact_direct_call(consumer, argument_points.as_slice()) {
        return None;
    }
    Some((consumer, owned))
}

#[derive(Clone, Copy)]
enum LocalChoiceUse {
    Observe(CfgPointId),
    Return { call: OccurrenceOrdinal, output: OccurrenceOrdinal },
    MixedReturn { call: OccurrenceOrdinal, outputs: [OccurrenceOrdinal; 2], lanes: MixedOwnerResultLanes },
    Consume { point: CfgPointId, ordinal: OccurrenceOrdinal, slot: usize },
}

#[derive(Clone)]
struct LocalChoiceRecommit {
    slot: usize,
    point: CfgPointId,
    ordinal: OccurrenceOrdinal,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LocalSiblingState {
    Unused,
    Observed,
    Retired,
}

#[derive(Clone, Copy)]
struct LocalChoiceConsumer {
    point: CfgPointId,
    ordinal: OccurrenceOrdinal,
    slot: usize,
    retained_unless: Option<OccurrenceOrdinal>,
}

#[derive(Clone)]
struct LocalChoiceSibling {
    conditional: OccurrenceOrdinal,
    item: usize,
    join: CfgPointId,
    leaves: BTreeSet<CfgPointId>,
    consumer: Option<LocalChoiceConsumer>,
    alternative_consumer: Option<LocalChoiceConsumer>,
}

#[derive(Clone)]
pub(super) struct LocalReceiptChoice {
    block: BlockOrdinal,
    item: Option<usize>,
    conditional: OccurrenceOrdinal,
    leaves: BTreeSet<CfgPointId>,
    use_site: LocalChoiceUse,
    guarded_primary: Option<LocalChoiceConsumer>,
    recommits: Vec<LocalChoiceRecommit>,
    sibling_calls: Vec<CfgPointId>,
    sibling_choices: Vec<LocalChoiceSibling>,
    joined_birth: CfgPointId,
    exit: CfgPointId,
}

impl ClosedBody {
    fn selected_receipt_release(
        &mut self, receipt: OccurrenceOrdinal, consumer: Option<LocalChoiceConsumer>,
    ) -> Result<Option<Option<usize>>, String> {
        match consumer {
            None => Ok(Some(None)),
            Some(LocalChoiceConsumer { ordinal, retained_unless: Some(condition), .. }) => {
                let guard = self.conditional_guard_count;
                self.conditional_guard_count += 1;
                self.conditional_inputs.entry(condition.0).or_default().guards
                    .push((guard, [ReceiptGate::Transferred, ReceiptGate::Retained]));
                if self.deferred_call_inputs.insert(ordinal.0, receipt.0).is_some() {
                    return Err("duplicate conditional selected receipt transfer".into());
                }
                Ok(Some(Some(guard)))
            }
            Some(_) => Ok(None),
        }
    }
}

// Reuse the typed occurrence inventory across the primary choice and its
// independent siblings. Ambiguous rows never select an arbitrary witness.
struct LocalChoiceOccurrences<'a> {
    regions: HashMap<OccurrenceOrdinal, Option<&'a ConditionalInputRegion>>,
    calls: HashMap<OccurrenceOrdinal, Option<CfgPointId>>,
}

impl<'a> LocalChoiceOccurrences<'a> {
    fn from_facts(facts: &'a AggregateFlowResult) -> Self {
        let mut regions = HashMap::new();
        for region in facts.conditional_input_regions.values() {
            regions.entry(region.expression).and_modify(|row| *row = None).or_insert(Some(region));
        }
        let mut calls = HashMap::new();
        for (&point, &occurrence) in &facts.calls {
            calls.entry(occurrence).and_modify(|row| *row = None).or_insert(Some(point));
        }
        Self { regions, calls }
    }

    fn region(&self, expression: OccurrenceOrdinal) -> Option<ConditionalInputRegion> {
        self.regions.get(&expression).copied().flatten().copied()
    }
}

impl LocalReceiptChoice {
    fn all_producers(&self) -> impl Iterator<Item = &CfgPointId> {
        self.leaves.iter().chain(&self.sibling_calls)
            .chain(self.sibling_choices.iter().flat_map(|choice| choice.leaves.iter()))
    }


}

pub(super) fn checked_mixed_local_choice(
    body: Body<'_>, mut relay: impl FnMut(&ByteSpan) -> Option<usize>, mut factory: impl FnMut(&ByteSpan) -> bool,
) -> Option<LocalReceiptChoice> {
    let facts = body.facts?;
    if !facts.can_seal_selected_mixed() || !body.has_mixed_struct_result() { return None; }
    let target = |point: CfgPointId| {
        let CfgPointKind::Call { output: 0, target: ResolvedCallTarget::ModuleCallable {
            source, declaration_span, concrete: ConcreteCallSelection::Declaration,
        }, .. } = &body.cfg.points.get(point.0)?.kind else { return None };
        if source != body.source { return None; }
        let ordinal = facts.calls.get(&point)?;
        if body.sites.declared_unsafe_calls.contains(&ordinal.0) { return None; }
        Some(declaration_span)
    };
    let choice = body.local_receipt_choice(|point| relay(target(point)?))?;
    if !matches!(choice.use_site, LocalChoiceUse::MixedReturn { .. })
        || !choice.sibling_choices.is_empty()
        || !choice.all_producers().all(|&point| target(point).is_some_and(&mut factory))
    {
        return None;
    }
    Some(choice)
}

pub(super) struct Body<'a> {
    pub(super) facts: Option<&'a AggregateFlowResult>,
    pub(super) cfg: &'a ScalarReferenceCfg,
    pub(super) sites: &'a FunctionCallSites,
    pub(super) source: &'a SourceIdentity,
    pub(super) is_monomorphic: bool,
    pub(super) supports_input_result: bool,
}

impl Body<'_> {
    pub(super) fn is_exact_local_owner_factory(&self) -> bool {
        let Some(facts) = self.facts else { return false };
        if !self.is_monomorphic || !facts.calls.is_empty() || !facts.mixed_result_calls.is_empty()
            || !facts.unsupported.is_empty() || !facts.unproved_receipt_loans.is_empty()
            || !self.sites.boundary.parameters.iter().all(|parameter| ordinary_value(&parameter.ty))
            || !matches!(self.sites.boundary.root_outputs.as_slice(), [output] if matches!(output.ty, ScalarType::Struct(_)))
        { return false; }
        let mut owners = self.return_owners();
        let Some(Some(owner @ OwnerSource::Allocation(point))) = owners.next() else { return false };
        facts.allocation_slots.contains_key(&point) && owners.all(|next| next == Some(owner))
    }

    fn mixed_result_lanes(&self) -> Option<MixedOwnerResultLanes> {
        let [RootOutputType { output: 0, ty: first }, RootOutputType { output: 1, ty: second }] =
            self.sites.boundary.root_outputs.as_slice() else { return None };
        mixed_owner_result_lanes(first, second)
    }

    fn has_mixed_struct_result(&self) -> bool {
        self.mixed_result_lanes().is_some()
    }

    fn local_receipt_choice(
        &self,
        mut exact_relay: impl FnMut(CfgPointId) -> Option<usize>,
    ) -> Option<LocalReceiptChoice> {
        let facts = self.facts?;
        if !self.is_monomorphic || facts.calls.len() < 2 { return None; }
        let outputs = &self.sites.boundary.root_outputs;
        let mixed = self.mixed_result_lanes();
        let owner_lane = mixed.map_or(0, |lanes| lanes.owner);
        let output_ty = outputs.get(owner_lane)?;
        let scalar_ty = &outputs[mixed.map_or(0, |lanes| lanes.scalar)].ty;
        if mixed.is_none() && outputs.len() != 1 { return None; }
        let returns_owner = matches!(output_ty.ty, ScalarType::Struct(_));
        if !returns_owner && !ordinary_value(&output_ty.ty) { return None; }
        let structure = &self.sites.structure;
        let root = structure.root;
        let items = &structure.blocks.get(root.0)?.items;
        let (items, output_items) = items.split_at(items.len().checked_sub(outputs.len())?);
        let result = &output_items[owner_lane];
        let (bind, alias, before_consume) = match items {
            [] if !returns_owner => return self.immediate_receipt_choice(result, output_ty),
            [bind, alias] if matches!(&alias.kind, BlockItemKind::Binding(view)
                if matches!(view.receivers(), [receiver] if matches!(receiver.ty, ScalarType::CheckedReference { .. }))) =>
                (bind, Some(alias), &[][..]),
            [bind, before_consume @ ..] => (bind, None, before_consume),
            _ => return None,
        };
        let (BlockItemKind::Binding(binding), BlockItemKind::FinalOutput(output)) = (&bind.kind, &result.kind)
            else { return None };
        let [receiver] = binding.receivers() else { return None };
        let BindingInitialization::Outputs(init) = &binding.initialization else { return None };
        let ScalarType::Struct(descriptor) = &receiver.ty else { return None };
        if (returns_owner && (receiver.ty != output_ty.ty || alias.is_some()))
            || !init.secondary.is_empty() || output.output != owner_lane
            || structure.checked_types.expressions.get(&init.primary) != Some(&receiver.ty)
            || structure.checked_types.expressions.get(&output.expression) != Some(&output_ty.ty)
        { return None; }
        if !matches!(self.sites.conditionals.get(&init.primary), Some(ConditionalRegion::Value { .. })) {
            return None;
        }
        let region = facts.conditional_input_regions.values().find(|region| region.expression == init.primary)?;
        let points = &self.cfg.points;
        let join = points.get(region.join.0)?;
        let scope = points.first()?.scope;
        let next = |point: CfgPointId| linear_successor(points, point).and_then(|p| points.get(p.0));
        let installed = next(join.id)?;
        let read = next(installed.id)?;
        let CfgPointKind::Bind { binding: holder } = &installed.kind else { return None };
        if [join, installed, read].into_iter().any(|point| point.scope != scope)
            || holder.declaration_span != receiver.span || !matches!(join.kind, CfgPointKind::Join)
            || join.source_span.range != self.sites.occurrences.get(init.primary.0)?.span
        { return None; }
        let mut read = read;
        let mut holder = holder;
        let mut current_producer = None;
        let mut recommits = Vec::new();
        // The original joined binding needs its prepared reader certificate.
        // Once recommitted, additionally require the issued loan and exact
        // current producer from ordinary receipt liveness, not the old key.
        let certified_reader = |producer: Option<CfgPointId>, call, input, ordinal| {
            facts.local_choice_reader_calls.get(&call) == Some(&(input, ordinal))
                && producer.is_none_or(|producer|
                    facts.immediate_receipt_reads.get(&call) == Some(&Some((ordinal, input, producer))))
        };
        let before_consume = if let Some((BlockItem {
            kind: BlockItemKind::Assignment { group }, ..
        }, rest)) = before_consume.split_first() {
            // Only a direct resolved ordinary field of the exact selected
            // descriptor may be updated. This changes metadata, never backing.
            let group = self.sites.assignments.get(&(group.block, group.item))?;
            let evaluations = group.rhs_evaluations();
            let [rhs] = evaluations.as_slice() else { return None };
            let destinations = group.destinations();
            let [slot] = destinations.as_slice() else { return None };
            let AssignmentReplacement::Resolved(ty) = &slot.replacement else { return None };
            if !ordinary_value(ty) || group.projected_outputs().len() != 0
                || structure.checked_types.expressions.get(&rhs.expression) != Some(ty)
                || structure.checked_types.places.get(&slot.destination) != Some(ty)
                || !matches!(read.kind, CfgPointKind::Evaluate(
                    ScalarExpression::Boolean { .. } | ScalarExpression::Char { .. } |
                    ScalarExpression::Integer { .. } | ScalarExpression::Float { .. }))
                || read.source_span.range != self.sites.occurrences.get(rhs.expression.0)?.span
            { return None; }
            let OccurrenceNode::Place(base) = *structure.edges.get(&(
                OccurrenceParent::Place(slot.destination), OccurrenceEdge::PlaceBase,
            ))? else { return None };
            let write = next(read.id)?;
            let CfgPointKind::Assign { target, rhs_point, .. } = &write.kind else { return None };
            let ScalarPlace::Field { base: written, field: ScalarFieldReference::Resolved(field), .. } =
                &target.place else { return None };
            if !matches!(written.as_ref(), ScalarPlace::Name { .. }) || &field.structure != descriptor
                || &target.binding != holder || *rhs_point != read.id || write.scope != scope
                || write.source_span.range != slot.target_span
                || !matches!(target.projections.as_slice(),
                    [ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(projection))] if projection == field)
                || !matches!(self.sites.prepared_named_place_root(base),
                    Some(NamedPlaceRootIdentity::Lexical(binding)) if binding == holder)
            { return None; }
            read = next(write.id)?;
            if read.scope != scope { return None; }
            rest
        } else {
            before_consume
        };
        // The authored root steps and their exact linear CFG corridor define
        // the search. A saved scalar can survive a whole-descriptor handoff;
        // each new loan still proves the exact current holder and receipt.
        let mut saved_observations = Vec::new();
        let mut observations = 0;
        let mut guarded_primary = None;
        // The exact lexical binder identifies each independent receipt; a
        // monotonically ordered birth list authenticates source order.
        let occurrences = LocalChoiceOccurrences::from_facts(facts);
        let mut sibling_slots = HashMap::<&ReferenceBindingId, usize>::new();
        let mut siblings = Vec::<(CfgPointId, Option<usize>, LocalSiblingState)>::new();
        let mut sibling_calls = Vec::new();
        let mut sibling_choices = Vec::<LocalChoiceSibling>::new();
        for step in before_consume {
            let position = step.position;
            if let BlockItemKind::Evaluation { expression } = step.kind {
                if let Some((identity, field)) = self.sites.prepared_lexical_member(expression) {
                    if let Some((_, _, state)) = sibling_slots.get(identity).and_then(|&index| siblings.get_mut(index)) {
                        if *state == LocalSiblingState::Retired || !structure.checked_types.expressions.get(&expression).is_some_and(ordinary_value)
                            || read.source_span.range != self.sites.occurrences.get(expression.0)?.span
                            || !matches!(&read.kind, CfgPointKind::ReadPlace { pointer_point: None, reads_origin: false,
                                candidates, .. } if matches!(candidates.as_slice(), [place] if &place.binding == identity &&
                                matches!(place.projections.as_slice(),
                                    [ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(found))] if found == field)))
                        { return None; }
                        read = next(read.id)?;
                        if read.scope != scope { return None; }
                        *state = LocalSiblingState::Observed;
                        continue;
                    }
                }
                // A secondary selected receipt can independently enter the
                // usual closed owning-formal graph before the primary exits.
                // Find its exact lexical owning argument; never search calls
                // or flow points for a substitute after a failed proof.
                let selected_conditional = match self.sites.conditionals.get(&expression) {
                    Some(ConditionalRegion::Unit { condition, then_block, .. }) =>
                        Some((*condition, *then_block, None)),
                    Some(ConditionalRegion::Value { condition, then_block, else_block, .. })
                        if !sibling_choices.is_empty()
                            && structure.checked_types.expressions.get(&expression).is_some_and(ordinary_value) =>
                        Some((*condition, *then_block, Some(*else_block))),
                    _ => None,
                };
                let (call_expression, first, call_scope, conditional) =
                    if let Some((condition, then_block, alternative)) = selected_conditional {
                        let [item] = structure.blocks.get(then_block.0)?.items.as_slice() else { return None };
                        let call_expression = match (&item.kind, alternative) {
                            (BlockItemKind::Evaluation { expression }, None) => *expression,
                            (BlockItemKind::FinalOutput(output), Some(_)) if output.output == 0 => output.expression,
                            _ => return None,
                        };
                        let branch = next(read.id)?;
                        let region = facts.conditional_input_regions.get(&branch.id)?;
                        let join = points.get(region.join.0)?;
                        let entry = points.get(region.entries[0].0)?;
                        let first = next(entry.id)?;
                        if region.expression != expression || region.branch != branch.id
                            || structure.checked_types.expressions.get(&condition) != Some(&ScalarType::Bool)
                            || read.source_span.range != self.sites.occurrences.get(condition.0)?.span
                            || !matches!((self.sites.prepared_plain_name(condition), &read.kind),
                                (Some(PlainNameIdentity::Lexical(expected)), CfgPointKind::Read { binding }) if expected == binding)
                            || branch.scope != scope || join.scope != scope || branch.id >= join.id
                            || !matches!(branch.kind, CfgPointKind::Branch { .. })
                            || !matches!(join.kind, CfgPointKind::Join)
                            || branch.successors.as_slice() != region.entries
                            || (alternative.is_none() && (region.entries[1] != join.id || region.terminals[1] != branch.id))
                            || !matches!(entry.kind, CfgPointKind::ScopeEnter) || entry.scope == scope
                            || first.scope != entry.scope
                        { return None; }
                        (call_expression, first, entry.scope, Some((expression, region, alternative)))
                    } else {
                        (expression, read, scope, None)
                    };
                let owner_consumer = (|| {
                    if sibling_choices.is_empty() && conditional.is_none() { return None; }
                    let signature = self.sites.checked_call_signatures.get(&call_expression)?;
                    let (slot, ty) = signature.parameters.iter().enumerate()
                        .find(|(_, ty)| matches!(ty, ScalarType::Struct(_)))?;
                    let OccurrenceNode::Expression(argument) = *structure.edges.get(&(
                        OccurrenceParent::Expression(call_expression), OccurrenceEdge::CallArgument(slot),
                    ))? else { return None };
                    let PlainNameIdentity::Lexical(identity) = self.sites.prepared_plain_name(argument)? else { return None };
                    if identity == holder && conditional.is_some_and(|(_, _, alternative)| alternative.is_none()) {
                        Some((signature, slot, ty, identity, None))
                    } else {
                        let index = *sibling_slots.get(identity)?;
                        Some((signature, slot, ty, identity, Some(index)))
                    }
                })();
                if let Some((signature, slot, ty, binding, sibling_index)) = owner_consumer {
                    let [scalar] = signature.outputs.outputs.as_slice() else { return None };
                    if !ordinary_value(&scalar.ty)
                        || structure.checked_types.expressions.get(&call_expression) != Some(&scalar.ty)
                    { return None; }
                    let origin = if sibling_index.is_none() {
                        if returns_owner || saved_observations.is_empty() || position.checked_add(1)? != result.position {
                            return None;
                        }
                        current_producer.map(|producer| InputOrigin::Owner(OwnerSource::Call(producer)))
                    } else {
                        None
                    };
                    let (call, exact_slot, moved) = exact_owning_call_arguments(
                        points, first, call_scope, self.sites, call_expression, &signature.parameters, binding, ty,
                    )?;
                    let origins = facts.inputs.get(&(call.id, call_expression.0, slot, ArgumentProvenance::WholeMove(moved)))?;
                    if exact_slot != slot || call.scope != call_scope
                        || call.source_span.range != self.sites.occurrences.get(call_expression.0)?.span
                        || !origins.iter().copied().eq([origin])
                    { return None; }
                    let alternative_consumer = if let Some((conditional, region, Some(alternative))) = conditional {
                        let [item] = structure.blocks.get(alternative.0)?.items.as_slice() else { return None };
                        let BlockItemKind::FinalOutput(output) = &item.kind else { return None };
                        let other = self.sites.checked_call_signatures.get(&output.expression)?;
                        let [other_scalar] = other.outputs.outputs.as_slice() else { return None };
                        let entry = points.get(region.entries[1].0)?;
                        let exit = points.get(region.terminals[1].0)?;
                        if sibling_index.is_none() || output.output != 0 || other_scalar.ty != scalar.ty
                            || structure.checked_types.expressions.get(&output.expression) != Some(&scalar.ty)
                            || !matches!(entry.kind, CfgPointKind::ScopeEnter) || entry.scope == scope || entry.scope == call_scope
                            || !matches!(exit.kind, CfgPointKind::ScopeExit) || exit.scope != entry.scope
                            || next(exit.id)?.id != region.join
                        { return None; }
                        let (other_call, other_slot, other_move) = exact_owning_call_arguments(
                            points, next(entry.id)?, entry.scope, self.sites, output.expression, &other.parameters, binding, ty,
                        )?;
                        if other_call.id == call.id || other_call.scope != entry.scope || next(other_call.id)?.id != exit.id
                            || other_call.source_span.range != self.sites.occurrences.get(output.expression.0)?.span
                            || !facts.inputs.get(&(other_call.id, output.expression.0, other_slot,
                                ArgumentProvenance::WholeMove(other_move)))?.iter().copied().eq([origin])
                        { return None; }
                        Some(LocalChoiceConsumer {
                            point: other_call.id, ordinal: output.expression, slot: other_slot, retained_unless: Some(conditional),
                        })
                    } else { None };
                    read = if let Some((_, region, _)) = conditional {
                        let exit = next(call.id)?;
                        if exit.id != region.terminals[0] || exit.scope != call_scope
                            || !matches!(exit.kind, CfgPointKind::ScopeExit) || next(exit.id)?.id != region.join
                        { return None; }
                        next(region.join)?
                    } else {
                        next(call.id)?
                    };
                    if read.scope != scope { return None; }
                    let consumer = LocalChoiceConsumer {
                        point: call.id, ordinal: call_expression, slot,
                        retained_unless: conditional.map(|(condition, _, _)| condition),
                    };
                    if let Some(index) = sibling_index {
                        let (_, choice_index, state) = &mut siblings[index];
                        let sibling = sibling_choices.get_mut((*choice_index)?)?;
                        if *state == LocalSiblingState::Retired || sibling.consumer.replace(consumer).is_some() {
                            return None;
                        }
                        sibling.alternative_consumer = alternative_consumer;
                        // Even with a bypass, only cleanup may see the
                        // receipt again: its lexical holder is retired.
                        *state = LocalSiblingState::Retired;
                    } else if guarded_primary.replace(consumer).is_some() {
                        return None;
                    }
                    continue;
                }
                if conditional.is_some() { return None; }
            }
            let relay_step = match &step.kind {
                BlockItemKind::Binding(step) => match step.receivers() {
                    [next] if matches!(next.ty, ScalarType::Struct(_)) => Some((step, next)),
                    _ => None,
                },
                _ => None,
            };
            if let Some((step, next_receiver)) = relay_step {
                let BindingInitialization::Outputs(step_init) = &step.initialization else { return None };
                if let Some(ConditionalRegion::Value { condition, .. }) = self.sites.conditionals.get(&step_init.primary) {
                    if !step_init.secondary.is_empty()
                        || structure.checked_types.expressions.get(&step_init.primary) != Some(&next_receiver.ty)
                        || structure.checked_types.expressions.get(condition) != Some(&ScalarType::Bool)
                        || read.source_span.range != self.sites.occurrences.get(condition.0)?.span
                        || !matches!((self.sites.prepared_plain_name(*condition), &read.kind),
                            (Some(PlainNameIdentity::Lexical(expected)), CfgPointKind::Read { binding }) if expected == binding)
                    { return None; }
                    let branch = next(read.id)?;
                    let region = facts.conditional_input_regions.get(&branch.id)?;
                    let sibling_join = points.get(region.join.0)?;
                    let installed = next(sibling_join.id)?;
                    let CfgPointKind::Bind { binding } = &installed.kind else { return None };
                    if region.expression != step_init.primary || region.branch != branch.id || branch.scope != scope
                        || !matches!(branch.kind, CfgPointKind::Branch { .. })
                        || sibling_join.id <= join.id || installed.scope != scope
                        || binding == holder || binding.declaration_span != next_receiver.span
                        || siblings.last().is_some_and(|(prior, _, _)| *prior >= sibling_join.id)
                        || sibling_slots.insert(binding, siblings.len()).is_some()
                    { return None; }
                    let leaves = self.local_choice_leaves(step_init.primary, &next_receiver.ty, Some(region.branch), &occurrences)?;
                    siblings.push((sibling_join.id, Some(sibling_choices.len()), LocalSiblingState::Unused));
                    sibling_choices.push(LocalChoiceSibling {
                        conditional: step_init.primary, item: position, join: sibling_join.id, leaves,
                        consumer: None, alternative_consumer: None,
                    });
                    read = next(installed.id)?;
                    if read.scope != scope { return None; }
                    continue;
                }
                let signature = self.sites.checked_call_signatures.get(&step_init.primary)?;
                let [returned] = signature.outputs.outputs.as_slice() else { return None };
                if !step_init.secondary.is_empty() || returned.ty != next_receiver.ty
                    || structure.checked_types.expressions.get(&step_init.primary) != Some(&returned.ty)
                { return None; }
                if signature.parameters.iter().all(ordinary_value) {
                    let (call, None) = exact_ordered_call_arguments(
                        points, read, scope, self.sites, step_init.primary, &signature.parameters, None,
                    )? else { return None };
                    let installed = next(call.id)?;
                    let CfgPointKind::Bind { binding } = &installed.kind else { return None };
                    if call.scope != scope || installed.scope != scope || call.id <= join.id
                        || facts.calls.get(&call.id) != Some(&step_init.primary)
                        || !facts.direct_receipt_bindings.get(&call.id).is_some_and(|(site, owner)|
                            *site == installed.id && owner == binding)
                        || binding == holder || binding.declaration_span != next_receiver.span
                        || siblings.last().is_some_and(|(prior, _, _)| *prior >= call.id)
                        || sibling_slots.insert(binding, siblings.len()).is_some()
                    { return None; }
                    read = next(installed.id)?;
                    if read.scope != scope { return None; }
                    siblings.push((call.id, None, LocalSiblingState::Unused));
                    sibling_calls.push(call.id);
                    continue;
                }
                if next_receiver.ty != receiver.ty { return None; }
                let (call, slot, moved) = exact_owning_call_arguments(
                    points, read, scope, self.sites, step_init.primary, &signature.parameters, holder, &receiver.ty,
                )?;
                let relay_slot = exact_relay(call.id)?;
                let origins = facts.inputs.get(&(call.id, step_init.primary.0, slot, ArgumentProvenance::WholeMove(moved)))?;
                let installed = next(call.id)?;
                let CfgPointKind::Bind { binding } = &installed.kind else { return None };
                if current_producer.is_some_and(|previous| previous >= call.id)
                    || slot != relay_slot || call.scope != scope || installed.scope != scope
                    || facts.calls.get(&call.id) != Some(&step_init.primary)
                    || facts.unproved_receipt_loans.contains_key(&call.id)
                    || !origins.iter().copied().eq([current_producer.map(|point| InputOrigin::Owner(OwnerSource::Call(point)))])
                    || !facts.direct_receipt_bindings.get(&call.id).is_some_and(|(site, holder)|
                        *site == installed.id && holder == binding)
                    || binding == holder || binding.declaration_span != next_receiver.span
                    || sibling_slots.contains_key(binding)
                { return None; }
                read = next(installed.id)?;
                if read.scope != scope { return None; }
                holder = binding;
                current_producer = Some(call.id);
                recommits.push(LocalChoiceRecommit { slot, point: call.id, ordinal: step_init.primary });
                continue;
            }
            observations += 1;
            // An immediate noescape loan may leave a scalar, never an alias.
            let (observation, saved) = match &step.kind {
                BlockItemKind::Evaluation { expression } => (*expression, None),
                BlockItemKind::Binding(saved) => {
                    let [receiver] = saved.receivers() else { return None };
                    let BindingInitialization::Outputs(init) = &saved.initialization else { return None };
                    if &receiver.ty != scalar_ty || !init.secondary.is_empty()
                        || structure.checked_types.expressions.get(&init.primary) != Some(&receiver.ty)
                    { return None; }
                    (init.primary, Some(receiver))
                }
                _ => return None,
            };
            let signature = self.sites.checked_call_signatures.get(&observation)?;
            let [parameter @ ScalarType::CheckedReference {
                mutability: ScalarReferenceMutability::Shared, inner,
            }] = signature.parameters.as_slice() else { return None };
            let [result] = signature.outputs.outputs.as_slice() else { return None };
            if !ordinary_value(&result.ty) || self.sites.declared_unsafe_calls.contains(&observation.0)
                || structure.checked_types.expressions.get(&observation) != Some(&result.ty)
            { return None; }
            let OccurrenceNode::Expression(argument) = *structure.edges.get(&(
                OccurrenceParent::Expression(observation), OccurrenceEdge::CallArgument(0),
            ))? else { return None };
            let CfgPointKind::Borrow { place, loan } = &read.kind else { return None };
            let reader = next(read.id)?;
            if structure.checked_types.expressions.get(&argument) != Some(parameter)
                || read.source_span.range != self.sites.occurrences.get(argument.0)?.span
                || reader.source_span.range != self.sites.occurrences.get(observation.0)?.span
                || reader.scope != scope || !exact_local_choice_shared_borrow(place, loan, holder, descriptor, &receiver.ty, inner)
                || !certified_reader(current_producer, reader.id, read.id, observation)
                || !matches!(&reader.kind, CfgPointKind::Call { output: 0, target: ResolvedCallTarget::ModuleCallable {
                    concrete: ConcreteCallSelection::Declaration, .. }, argument_points, .. }
                    if argument_points.as_slice() == [read.id])
            { return None; }
            let after_reader = next(reader.id)?;
            if after_reader.scope != scope { return None; }
            if let Some(saved) = saved {
                let CfgPointKind::Bind { binding } = &after_reader.kind else { return None };
                if &saved.ty != &result.ty || binding == holder || binding.declaration_span != saved.span
                    // The provisional scalar call/bind can have no frozen origin
                    // row yet; its prepared ordinary signature and receiver prove
                    // that no checked or owning output is installed here.
                    || !after_reader.possible_origins.as_ref().is_none_or(BTreeSet::is_empty)
                { return None; }
                let transfer = next(after_reader.id)?;
                if transfer.scope != scope { return None; }
                read = transfer;
                saved_observations.push(binding);
            } else {
                read = after_reader;
            }
        }
        let saved_count = saved_observations.len();
        if siblings.iter().any(|(_, _, state)| *state == LocalSiblingState::Unused) { return None; }
        let leaves = self.local_choice_leaves(init.primary, &receiver.ty, None, &occurrences)?;
        if !Self::covers_local_choice_calls(facts, &leaves, &recommits, &sibling_calls, &sibling_choices) {
            return None;
        }
        if returns_owner {
            let step = recommits.last()?;
            let mut value_points = [CfgPointId(0); 2];
            let mut ordinals = [OccurrenceOrdinal(0); 2];
            let mut cursor = read;
            for (lane, item) in output_items.iter().enumerate() {
                let BlockItemKind::FinalOutput(out) = &item.kind else { return None };
                let span = self.sites.occurrences.get(out.expression.0)?.span;
                if out.output != lane || cursor.scope != scope || cursor.source_span.range != span
                    || structure.checked_types.expressions.get(&out.expression) != Some(&outputs[lane].ty)
                { return None; }
                value_points[lane] = cursor.id;
                ordinals[lane] = out.expression;
                let binding = if lane == owner_lane {
                    holder
                } else {
                    if saved_count != 1 { return None; }
                    saved_observations[0]
                };
                if !matches!(self.sites.prepared_plain_name(out.expression), Some(PlainNameIdentity::Lexical(found)) if found == binding)
                    || !matches!(&cursor.kind, CfgPointKind::Read { binding: found } if found == binding)
                { return None; }
                cursor = next(cursor.id)?;
                if lane == owner_lane {
                    if cursor.scope != scope || cursor.source_span.range != span
                        || !matches!(&cursor.kind, CfgPointKind::Move { owner, place, ty } if owner == binding
                            && &place.binding == binding && place.projections.is_empty() && ty == &receiver.ty)
                    { return None; }
                    cursor = next(cursor.id)?;
                }
            }
            for (lane, value) in value_points.iter().take(outputs.len()).enumerate() {
                if cursor.scope != scope || !matches!(cursor.kind,
                    CfgPointKind::ReturnOutput { output, value_point, checked: false } if output == lane && value_point == *value)
                { return None; }
                cursor = next(cursor.id)?;
            }
            if (mixed.is_none() && saved_count != 0) || cursor.scope != scope
                || !matches!(cursor.kind, CfgPointKind::ScopeExit)
                || !self.return_owners().eq([Some(OwnerSource::Call(step.point))])
            { return None; }
            let use_site = if let Some(lanes) = mixed {
                LocalChoiceUse::MixedReturn { call: step.ordinal, outputs: ordinals, lanes }
            } else {
                LocalChoiceUse::Return { call: step.ordinal, output: ordinals[0] }
            };
            return Some(LocalReceiptChoice {
                block: root, item: Some(bind.position), conditional: init.primary,
                leaves, use_site, guarded_primary, recommits, sibling_calls, sibling_choices,
                joined_birth: join.id, exit: cursor.id,
            });
        }
        let end_use = |last: &ReferenceFlowPoint| {
            let returned = next(last.id)?;
            let exit = next(returned.id)?;
            ([last, returned, exit].into_iter().all(|point| point.scope == scope)
                && last.source_span.range == self.sites.occurrences.get(output.expression.0)?.span
                && matches!(returned.kind, CfgPointKind::ReturnOutput { output: 0, value_point, checked: false }
                    if value_point == last.id)
                && matches!(exit.kind, CfgPointKind::ScopeExit)).then_some(exit.id)
        };
        // Only the immutable outputs of certified observations and literal
        // operands may enter this exact postfix continuation.
        let scalar_tail = |start: CfgPointId, expression: OccurrenceOrdinal, terminal: &dyn Fn(&ReferenceFlowPoint) -> bool| {
            let authored = self.sites.occurrences.get(expression.0)?.span;
            let mut cursor = points.get(start.0)?;
            let mut depth = 0usize;
            let mut remaining = saved_observations.iter().copied().map(|binding| (binding, false))
                .collect::<HashMap<_, _>>();
            if remaining.len() != saved_count { return None; }
            let mut unread = saved_count;
            loop {
                let span = cursor.source_span.range;
                if cursor.scope != scope || span.start < authored.start || span.end > authored.end {
                    return None;
                }
                let arity = match &cursor.kind {
                    CfgPointKind::Read { binding } => {
                        let seen = remaining.get_mut(binding)?;
                        if !std::mem::replace(seen, true) { unread -= 1; }
                        0
                    }
                    CfgPointKind::Evaluate(ScalarExpression::Boolean { .. } | ScalarExpression::Char { .. }
                        | ScalarExpression::Integer { .. } | ScalarExpression::Float { .. }) => 0,
                    CfgPointKind::Evaluate(ScalarExpression::Unary {
                        operator: UnaryOperator::Negate | UnaryOperator::BitwiseNot | UnaryOperator::LogicalNot, ..
                    }) => 1,
                    CfgPointKind::Evaluate(ScalarExpression::Binary {
                        operator: BinaryOperator::Add | BinaryOperator::Subtract | BinaryOperator::Multiply
                            | BinaryOperator::BitAnd | BinaryOperator::BitOr | BinaryOperator::BitXor
                            | BinaryOperator::Equal | BinaryOperator::NotEqual | BinaryOperator::Less
                            | BinaryOperator::LessEqual | BinaryOperator::Greater | BinaryOperator::GreaterEqual, ..
                    }) => 2,
                    _ => return None,
                };
                depth = depth.checked_sub(arity)? + 1;
                let successor = next(cursor.id)?;
                if successor.id <= cursor.id { return None; }
                if terminal(successor) {
                    return (unread == 0 && depth == 1).then_some(cursor.id);
                }
                cursor = successor;
            }
        };
        let saved_exit = if saved_count == 0 { None } else {
            let last = scalar_tail(read.id, output.expression, &|p|
                matches!(p.kind, CfgPointKind::ReturnOutput { .. }));
            last.and_then(|id| end_use(&points[id.0]))
        };
        if guarded_primary.is_some() && saved_exit.is_none() { return None; }
        let scalar_call = if saved_count > 0 && saved_exit.is_none() {
            let OccurrenceNode::Expression(left) = *structure.edges.get(&(
                OccurrenceParent::Expression(output.expression), OccurrenceEdge::BinaryLeft,
            ))? else { return None };
            if structure.checked_types.expressions.get(&left) != Some(&output_ty.ty) {
                return None;
            }
            left
        } else { output.expression };
        let exit;
        let use_site = if let Some(saved_exit) = saved_exit {
            exit = saved_exit;
            // Only the ordinary result survives; the receipt remains with the
            // caller and is discharged at the existing lexical exit.
            LocalChoiceUse::Observe(exit)
        } else if let Some((observed, field)) = self.sites.prepared_lexical_member(output.expression) {
            if alias.is_some() || observations != 0 || observed != holder || &field.structure != descriptor
                || !matches!(&read.kind, CfgPointKind::ReadPlace { pointer_point: None, reads_origin: false,
                    candidates, .. } if matches!(candidates.as_slice(), [place] if &place.binding == holder &&
                        matches!(place.projections.as_slice(),
                            [ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(found))] if found == field)))
            { return None; }
            exit = end_use(read)?;
            LocalChoiceUse::Observe(exit)
        } else {
            let signature = self.sites.checked_call_signatures.get(&scalar_call)?;
            let [scalar] = signature.outputs.outputs.as_slice() else { return None };
            if scalar.ty != output_ty.ty { return None; }
            if let [parameter @ ScalarType::CheckedReference {
                mutability: ScalarReferenceMutability::Shared, inner,
            }] = signature.parameters.as_slice() {
                if self.sites.declared_unsafe_calls.contains(&scalar_call.0) { return None; }
                let OccurrenceNode::Expression(argument) = *structure.edges.get(&(
                    OccurrenceParent::Expression(scalar_call), OccurrenceEdge::CallArgument(0),
                ))? else { return None };
                let argument_span = self.sites.occurrences.get(argument.0)?.span;
                let CfgPointKind::Borrow { place, loan } = &read.kind else { return None };
                if observations != 0
                    || structure.checked_types.expressions.get(&argument) != Some(parameter)
                    || !exact_local_choice_shared_borrow(place, loan, holder, descriptor, &receiver.ty, inner)
                { return None; }
                let (input, borrow_expression) = if let Some(alias) = alias {
                    let BlockItemKind::Binding(view) = &alias.kind else { return None };
                    let [view_receiver] = view.receivers() else { return None };
                    let BindingInitialization::Outputs(init) = &view.initialization else { return None };
                    let view_bind = next(read.id)?;
                    let input = next(view_bind.id)?;
                    let PlainNameIdentity::Lexical(view_identity) = self.sites.prepared_plain_name(argument)?
                        else { return None };
                    if &view_receiver.ty != parameter || !init.secondary.is_empty()
                        || structure.checked_types.expressions.get(&init.primary) != Some(parameter)
                        || view_identity.declaration_span != view_receiver.span
                        || view_bind.scope != scope || input.scope != scope
                        || input.source_span.range != argument_span
                        || !matches!(&view_bind.kind, CfgPointKind::Bind { binding } if binding == view_identity)
                        || !matches!(&input.kind, CfgPointKind::Read { binding } if binding == view_identity)
                    { return None; }
                    (input, init.primary)
                } else {
                    (read, argument)
                };
                let reader = next(input.id)?;
                if read.source_span.range != self.sites.occurrences.get(borrow_expression.0)?.span
                    || !certified_reader(current_producer, reader.id, input.id, output.expression)
                    || !matches!(&reader.kind, CfgPointKind::Call { output: 0, target: ResolvedCallTarget::ModuleCallable {
                        concrete: ConcreteCallSelection::Declaration, .. }, argument_points, .. }
                        if argument_points.as_slice() == [input.id])
                { return None; }
                exit = end_use(reader)?;
                LocalChoiceUse::Observe(exit)
            } else {
                if alias.is_some() { return None; }
                let (consumer, owned_slot, moved) = exact_owning_call_arguments(
                    points, read, scope, self.sites, scalar_call, &signature.parameters, holder, &receiver.ty,
                )?;
                let origins = facts.inputs.get(&(consumer.id, scalar_call.0, owned_slot, ArgumentProvenance::WholeMove(moved)))?;
                if !origins.iter().copied().eq([current_producer.map(|point| InputOrigin::Owner(OwnerSource::Call(point)))]) {
                    return None;
                }
                if saved_count > 0 {
                    let OccurrenceNode::Expression(right) = *structure.edges.get(&(
                        OccurrenceParent::Expression(output.expression), OccurrenceEdge::BinaryRight,
                    ))? else { return None };
                    if consumer.scope != scope || consumer.source_span.range != self.sites.occurrences.get(scalar_call.0)?.span
                        || structure.checked_types.expressions.get(&right) != Some(&output_ty.ty)
                    { return None; }
                    let output_span = self.sites.occurrences.get(output.expression.0)?.span;
                    let outer_sum = |point: &ReferenceFlowPoint| point.source_span.range == output_span
                        && matches!(point.kind, CfgPointKind::Evaluate(ScalarExpression::Binary { operator: BinaryOperator::Add, .. }));
                    let tail = scalar_tail(next(consumer.id)?.id, right, &outer_sum)?;
                    let sum = next(tail)?;
                    exit = end_use(sum)?;
                } else {
                    exit = end_use(consumer)?;
                }
                LocalChoiceUse::Consume { point: consumer.id, ordinal: scalar_call, slot: owned_slot }
            }
        };
        Some(LocalReceiptChoice {
            block: root, item: Some(bind.position), conditional: init.primary,
            leaves, use_site, guarded_primary, recommits, sibling_calls, sibling_choices, joined_birth: join.id, exit,
        })
    }

    fn immediate_receipt_choice(&self, result: &BlockItem, output_ty: &RootOutputType) -> Option<LocalReceiptChoice> {
        let facts = self.facts?;
        let BlockItemKind::FinalOutput(output) = &result.kind else { return None };
        let checked = self.sites.checked_call_signatures.get(&output.expression)?;
        let [parameter @ ScalarType::Struct(_)] = checked.parameters.as_slice() else { return None };
        let [scalar] = checked.outputs.outputs.as_slice() else { return None };
        let structure = &self.sites.structure;
        let OccurrenceNode::Expression(conditional) = *structure.edges.get(&(
            OccurrenceParent::Expression(output.expression), OccurrenceEdge::CallArgument(0),
        ))? else { return None };
        if output.output != 0 || scalar.ty != output_ty.ty
            || structure.checked_types.expressions.get(&output.expression) != Some(&scalar.ty)
            || structure.checked_types.expressions.get(&conditional) != Some(parameter)
            || self.sites.declared_unsafe_calls.contains(&output.expression.0)
        { return None; }
        let points = &self.cfg.points;
        let scope = points.first()?.scope;
        let region = facts.conditional_input_regions.values().find(|region| region.expression == conditional)?;
        let join = points.get(region.join.0)?;
        let next = |id| points.get(linear_successor(points, id)?.0);
        let consumer = next(join.id)?;
        let returned = next(consumer.id)?;
        let exit = next(returned.id)?;
        if [join, consumer, returned, exit].into_iter().any(|point| point.scope != scope)
            || !matches!(join.kind, CfgPointKind::Join)
            || join.source_span.range != self.sites.occurrences.get(conditional.0)?.span
            || consumer.source_span.range != self.sites.occurrences.get(output.expression.0)?.span
            || !matches!(&consumer.kind, CfgPointKind::Call { output: 0, target: ResolvedCallTarget::ModuleCallable {
                concrete: ConcreteCallSelection::Declaration, .. }, argument_points, .. }
                if argument_points.as_slice() == [join.id])
            || !matches!(returned.kind, CfgPointKind::ReturnOutput { output: 0, value_point, checked: false }
                if value_point == consumer.id)
            || !matches!(exit.kind, CfgPointKind::ScopeExit)
        { return None; }
        let origins = facts.inputs.get(&(consumer.id, output.expression.0, 0, ArgumentProvenance::Unmoved))?;
        if origins.len() != 1 || !origins.contains(&None) { return None; }
        let leaves = self.local_choice_leaves(conditional, parameter, None, &LocalChoiceOccurrences::from_facts(facts))?;
        if leaves.len() != facts.calls.len() { return None; }
        Some(LocalReceiptChoice {
            block: structure.root, item: None, conditional, leaves,
            use_site: LocalChoiceUse::Consume { point: consumer.id, ordinal: output.expression, slot: 0 },
            guarded_primary: None, recommits: Vec::new(), sibling_calls: Vec::new(), sibling_choices: Vec::new(),
            joined_birth: join.id, exit: exit.id,
        })
    }

    fn local_choice_leaves(
        &self, conditional: OccurrenceOrdinal, ty: &ScalarType, independent: Option<CfgPointId>,
        occurrences: &LocalChoiceOccurrences<'_>,
    ) -> Option<BTreeSet<CfgPointId>> {
        let structure = &self.sites.structure;
        let points = &self.cfg.points;
        let root = points.first()?.scope;
        let next = |id| points.get(linear_successor(points, id)?.0);
        let typed_arms = |expression| match self.sites.conditionals.get(&expression)? {
            ConditionalRegion::Value { then_block, else_block, .. } => Some([*then_block, *else_block]),
            _ => None,
        };
        let mut pending = vec![(conditional, root, None)];
        let mut seen = HashSet::new();
        let mut leaves = BTreeSet::new();
        while let Some((expression, scope, nested_entry)) = pending.pop() {
            // Repeated occurrences still fail closure; tree size does not.
            if !seen.insert(expression) {
                return None;
            }
            let region = occurrences.region(expression)?;
            if expression == conditional && independent.is_some_and(|branch| branch != region.branch) {
                return None;
            }
            if independent.is_some() {
                let branch = points.get(region.branch.0)?;
                if branch.scope != scope || !matches!(branch.kind, CfgPointKind::Branch { .. })
                    || branch.successors.as_slice() != region.entries
                { return None; }
                if let Some(entry) = nested_entry {
                    let read = next(entry)?;
                    let Some(ConditionalRegion::Value { condition, .. }) =
                        self.sites.conditionals.get(&expression) else { return None; };
                    if read.scope != scope || next(read.id)?.id != region.branch
                        || read.source_span.range != self.sites.occurrences.get(condition.0)?.span
                        || !matches!((self.sites.prepared_plain_name(*condition), &read.kind),
                            (Some(PlainNameIdentity::Lexical(expected)), CfgPointKind::Read { binding }) if expected == binding)
                        || structure.checked_types.expressions.get(condition) != Some(&ScalarType::Bool)
                    { return None; }
                }
            }
            let join = points.get(region.join.0)?;
            if join.scope != scope || !matches!(join.kind, CfgPointKind::Join)
                || join.source_span.range != self.sites.occurrences.get(expression.0)?.span
            { return None; }
            for (side, block) in typed_arms(expression)?.into_iter().enumerate() {
                let [item] = structure.blocks.get(block.0)?.items.as_slice() else { return None };
                let BlockItemKind::FinalOutput(output) = &item.kind else { return None };
                let entry = points.get(region.entries[side].0)?;
                let terminal = points.get(region.terminals[side].0)?;
                if output.output != 0 || structure.checked_types.expressions.get(&output.expression) != Some(ty)
                    || terminal.scope != entry.scope || entry.scope == scope
                    || !matches!(terminal.kind, CfgPointKind::ScopeExit) || next(terminal.id)?.id != join.id
                { return None; }
                if let Some(reaching_call) = occurrences.calls.get(&output.expression) {
                    let id = (*reaching_call)?;
                    if points.get(id.0)?.scope != entry.scope || next(id)?.id != terminal.id || !leaves.insert(id) {
                        return None;
                    }
                    if independent.is_some() {
                        let signature = self.sites.checked_call_signatures.get(&output.expression)?;
                        let (call, None) = exact_ordered_call_arguments(
                            points, next(entry.id)?, entry.scope, self.sites, output.expression, &signature.parameters, None,
                        )? else { return None };
                        if call.id != id { return None; }
                    }
                } else {
                    let child = occurrences.region(output.expression)?;
                    if points.get(child.join.0)?.scope != entry.scope || next(child.join)?.id != terminal.id {
                        return None;
                    }
                    pending.push((output.expression, entry.scope, Some(entry.id)));
                }
            }
        }
        Some(leaves)
    }

    fn covers_local_choice_calls(
        facts: &AggregateFlowResult, primary: &BTreeSet<CfgPointId>, recommits: &[LocalChoiceRecommit],
        siblings: &[CfgPointId], choices: &[LocalChoiceSibling],
    ) -> bool {
        if recommits.is_empty() && siblings.is_empty() && choices.is_empty() {
            return primary.iter().eq(facts.calls.keys());
        }
        let seen = primary.iter().copied().chain(recommits.iter().map(|step| step.point))
            .chain(siblings.iter().copied()).chain(choices.iter().flat_map(|choice| choice.leaves.iter().copied()))
            .collect::<BTreeSet<_>>();
        let expected_count = primary.len() + recommits.len() + siblings.len()
            + choices.iter().map(|choice| choice.leaves.len()).sum::<usize>();
        seen.len() == expected_count && seen.iter().eq(facts.calls.keys())
    }

    fn structured_owner_return(&self) -> Option<StructuredOwnerReturn> {
        let facts = self.facts?;
        let [ty] = self.sites.boundary.root_outputs.as_slice() else { return None };
        if !matches!(ty.ty, ScalarType::Struct(_)) { return None; }
        let structure = &self.sites.structure;
        let output_at = |block: BlockOrdinal| {
            let mut outputs = structure.blocks[block.0].final_outputs();
            let output = outputs.next()?;
            (output.output == 0 && outputs.next().is_none()).then_some(output.expression)
        };
        let output = output_at(structure.root)?;
        let (conditional, binding, complete) = if matches!(self.sites.conditionals.get(&output), Some(ConditionalRegion::Value { .. })) {
            (output, None, true)
        } else {
            let (conditional, item, exact) = self.structured_root_binding(output, &ty.ty)?;
            (conditional, Some((structure.root, item, conditional)), exact)
        };
        let mut result = StructuredOwnerReturn { local: BTreeMap::new(), named: BTreeMap::new(), output, binding, leaves: BTreeSet::new(), complete };
        let calls: BTreeMap<_, _> = facts.calls.iter().map(|(&point, &ordinal)| (ordinal.0, point)).collect();
        let mut pending = vec![(structure.root, conditional)];
        let mut visited = HashSet::new();
        while let Some((block, expression)) = pending.pop() {
            if !visited.insert(expression) {
                result.complete = false;
                continue;
            }
            if let Some(ConditionalRegion::Value { then_block, else_block, .. }) = self.sites.conditionals.get(&expression) {
                for block in [*else_block, *then_block] {
                    if let Some(child) = output_at(block) {
                        pending.push((block, child));
                    } else {
                        result.complete = false;
                    }
                }
            } else if let Some(&call) = calls.get(&expression.0) {
                if !result.leaves.insert(call) { result.complete = false; }
            } else if let Some(producer) = self.named_terminal_producer(block, expression, &calls, &ty.ty) {
                if !result.leaves.insert(producer) { result.complete = false; }
                result.named.insert(producer, (block, expression));
            } else if let Some(item) = self.structured_local_allocation(block, expression, &ty.ty) {
                if result.local.insert(block.0, (item, expression)).is_some() { result.complete = false; }
            } else {
                result.complete = false;
            }
        }
        Some(result)
    }

    fn structured_root_binding(
        &self, output: OccurrenceOrdinal, ty: &ScalarType,
    ) -> Option<(OccurrenceOrdinal, usize, bool)> {
        let structure = &self.sites.structure;
        let PlainNameIdentity::Lexical(identity) = self.sites.prepared_plain_name(output)? else { return None };
        let items = &structure.blocks.get(structure.root.0)?.items;
        let (conditional, item) = items.iter().rev().find_map(|item| {
            let BlockItemKind::Binding(binding) = &item.kind else { return None };
            let [receiver] = binding.receivers() else { return None };
            let BindingInitialization::Outputs(init) = &binding.initialization else { return None };
            (receiver.span == identity.declaration_span && &receiver.ty == ty && init.secondary.is_empty()
                && matches!(self.sites.conditionals.get(&init.primary), Some(ConditionalRegion::Value { .. }))
                && structure.checked_types.expressions.get(&init.primary) == Some(ty))
                .then_some((init.primary, item.position))
        })?;
        let exact = (|| {
            if items.len().checked_sub(2)? != item { return None; }
            let points = &self.cfg.points;
            let scope = points.first()?.scope;
            let region = self.facts?.conditional_input_regions.values().find(|region| region.expression == conditional)?;
            let join = points.get(region.join.0)?;
            let next = |point: &ReferenceFlowPoint| points.get(linear_successor(points, point.id)?.0)
                .filter(|next| next.scope == scope);
            let installed = next(join)?;
            let read = next(installed)?;
            let moved = next(read)?;
            let returned = next(moved)?;
            let span = self.sites.occurrences.get(output.0)?.span;
            (join.scope == scope && join.source_span.range == self.sites.occurrences.get(conditional.0)?.span
                && matches!(join.kind, CfgPointKind::Join | CfgPointKind::ConditionalOutput { .. })
                && matches!(&installed.kind, CfgPointKind::Bind { binding } if binding == identity)
                && read.source_span.range == span && moved.source_span.range == span
                && matches!(&read.kind, CfgPointKind::Read { binding } if binding == identity)
                && matches!(&moved.kind, CfgPointKind::Move { owner, place, ty: moved_ty }
                    if owner == identity && place.binding == *identity && place.projections.is_empty() && moved_ty == ty)
                && matches!(returned.kind, CfgPointKind::ReturnOutput { output: 0, value_point, checked: false }
                    if value_point == read.id)).then_some(())
        })().is_some();
        Some((conditional, item, exact))
    }

    fn structured_local_allocation(&self, block: BlockOrdinal, terminal: OccurrenceOrdinal, ty: &ScalarType) -> Option<usize> {
        let facts = self.facts?;
        let (read, allocation) = facts.structured_local_backings.get(&terminal.0).copied().flatten()?;
        let &(birth_block, item) = facts.allocation_slots.get(&allocation)?;
        if birth_block != block.0 || read <= allocation { return None }
        let PlainNameIdentity::Lexical(identity) = self.sites.prepared_plain_name(terminal)? else { return None };
        let points = &self.cfg.points;
        let read = points.get(read.0)?;
        let moved = points.get(linear_successor(points, read.id)?.0)?;
        let exit = points.get(linear_successor(points, moved.id)?.0)?;
        let span = self.sites.occurrences.get(terminal.0)?.span;
        (read.scope == points.get(allocation.0)?.scope && read.scope == moved.scope && moved.scope == exit.scope
            && read.scope != points.first()?.scope && read.source_span.range == span && moved.source_span.range == span
            && matches!(exit.kind, CfgPointKind::ScopeExit)
            && matches!(&read.kind, CfgPointKind::Read { binding } if binding == identity)
            && matches!(&moved.kind, CfgPointKind::Move { owner, place, ty: moved_ty }
                if owner == identity && place.binding == *identity && place.projections.is_empty() && moved_ty == ty))
            .then_some(item)
    }

    // Single-receiver, same-scope whole moves preserve the original receipt.
    // A linear observation corridor may read an ordinary scalar field or
    // pass an immediate checked loan to a sealed reader of the current holder.
    // A primitive literal store may update that holder without changing its backing.
    fn named_terminal_producer(
        &self, block: BlockOrdinal, terminal: OccurrenceOrdinal, calls: &BTreeMap<usize, CfgPointId>,
        ty: &ScalarType,
    ) -> Option<CfgPointId> {
        let (last, statements) = self.sites.structure.blocks.get(block.0)?.items.split_last()?;
        let BlockItemKind::FinalOutput(output) = &last.kind else { return None };
        if output.expression != terminal { return None }
        let mut use_ordinal = terminal;
        enum Observation<'a> {
            Field(&'a ReferenceBindingId, &'a ScalarStructFieldId, ByteSpan),
            Reader(OccurrenceOrdinal),
            Store { rhs: OccurrenceOrdinal, destination: OccurrenceOrdinal },
        }
        let facts = self.facts?;
        let mut links = Vec::new();
        let mut observations = Vec::new();
        let (producer, installed) = 'producer: {
            for item in statements.iter().rev() {
                if let BlockItemKind::Evaluation { expression } = &item.kind {
                    if !self.sites.structure.checked_types.expressions.get(expression).is_some_and(ordinary_value) {
                        return None;
                    }
                    if let Some((holder, field)) = self.sites.prepared_lexical_member(*expression) {
                        if !matches!(ty, ScalarType::Struct(descriptor) if *descriptor == field.structure) {
                            return None;
                        }
                        observations.push(Observation::Field(holder, field, self.sites.occurrences.get(expression.0)?.span));
                    } else if self.sites.checked_call_signatures.contains_key(expression) {
                        observations.push(Observation::Reader(*expression));
                    } else {
                        return None;
                    }
                    continue;
                }
                if let BlockItemKind::Assignment { group } = &item.kind {
                    let row = self.sites.assignments.get(&(group.block, group.item))?;
                    let [rhs] = row.rhs_evaluations().as_slice() else { return None };
                    let [slot] = row.installs().as_slice() else { return None };
                    if !row.projected_outputs().as_slice().is_empty()
                        || !matches!(&slot.replacement, AssignmentReplacement::Resolved(ty) if ordinary_value(ty))
                    {
                        return None;
                    }
                    observations.push(Observation::Store { rhs: rhs.expression, destination: slot.destination });
                    continue;
                }
                let BlockItemKind::Binding(bind) = &item.kind else { return None };
                let BindingInitialization::Outputs(init) = &bind.initialization else { return None };
                let [receiver] = bind.receivers() else { return None };
                let PlainNameIdentity::Lexical(identity) = self.sites.prepared_plain_name(use_ordinal)? else { return None };
                if &receiver.ty != ty || !init.secondary.is_empty() || receiver.span != identity.declaration_span {
                    return None;
                }
                links.push((identity, self.sites.occurrences.get(use_ordinal.0)?.span,
                    std::mem::take(&mut observations)));
                if let Some(&producer) = calls.get(&init.primary.0) {
                    let (bound, original) = facts.direct_receipt_bindings.get(&producer)?;
                    if original != identity { return None }
                    break 'producer (producer, *bound);
                }
                use_ordinal = init.primary;
            }
            return None;
        };
        let points = &self.cfg.points;
        let scope = points.get(producer.0)?.scope;
        let next = |point: &ReferenceFlowPoint| {
            let [id] = point.successors.as_slice() else { return None };
            points.get(id.0).filter(|next| next.scope == scope)
        };
        let mut bind = points.get(installed.0)?;
        let mut links = links.into_iter().rev().peekable();
        while let Some((identity, span, observations)) = links.next() {
            let mut cursor = bind;
            for observation in observations.into_iter().rev() {
                let observed = next(cursor)?;
                match observation {
                    Observation::Field(holder, field, observation_span) => {
                        let CfgPointKind::ReadPlace {
                            place: ScalarPlace::Field { base, field: ScalarFieldReference::Resolved(written), .. },
                            pointer_point: None, candidates, reads_origin: false,
                        } = &observed.kind else { return None };
                        let [candidate] = candidates.as_slice() else { return None };
                        if holder != identity || written != field || observed.source_span.range != observation_span
                            || !matches!(base.as_ref(), ScalarPlace::Name { .. }) || candidate.binding != *identity
                            || !matches!(candidate.projections.as_slice(),
                                [ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(field_id))] if field_id == field)
                        {
                            return None;
                        }
                        cursor = observed;
                    }
                    Observation::Store { rhs, destination } => {
                        if !matches!(&observed.kind, CfgPointKind::Evaluate(
                            ScalarExpression::Boolean { .. } | ScalarExpression::Char { .. } |
                            ScalarExpression::Integer { .. } | ScalarExpression::Float { .. }))
                            || observed.source_span.range != self.sites.occurrences.get(rhs.0)?.span
                        {
                            return None;
                        }
                        let write = next(observed)?;
                        if !matches!(&write.kind, CfgPointKind::Assign { target, rhs_point, .. }
                                if target.binding == *identity && *rhs_point == observed.id)
                            || facts.scalar_receipt_writes.get(&write.id) != Some(&Some((rhs, destination, producer)))
                        {
                            return None;
                        }
                        cursor = write;
                    }
                    Observation::Reader(ordinal) => {
                        let CfgPointKind::Borrow { place, .. } = &observed.kind else { return None };
                        let call = next(observed)?;
                        if &place.binding != identity
                            || facts.immediate_receipt_reads.get(&call.id) != Some(&Some((ordinal, observed.id, producer)))
                        {
                            return None;
                        }
                        cursor = call;
                    }
                }
            }
            let read = next(cursor)?;
            let moved = next(read)?;
            if bind.scope != scope || !matches!(&bind.kind, CfgPointKind::Bind { binding } if binding == identity)
                || read.source_span.range != span || moved.source_span.range != span
                || !matches!(&read.kind, CfgPointKind::Read { binding } if binding == identity)
                || !matches!(&moved.kind, CfgPointKind::Move { owner, place, ty: moved_ty }
                    if owner == identity && place.binding == *identity && place.projections.is_empty() && moved_ty == ty)
            {
                return None;
            }
            if links.peek().is_some() {
                bind = next(moved)?;
            }
        }
        Some(producer)
    }

    fn recommitted_root_output(&self, producer: CfgPointId) -> Option<(OccurrenceOrdinal, OccurrenceOrdinal)> {
        let facts = self.facts?;
        let [output] = self.sites.boundary.root_outputs.as_slice() else { return None };
        if output.output != 0 || !matches!(output.ty, ScalarType::Struct(_)) || facts.returns.len() != 1 {
            return None;
        }
        let (&returned, _) = facts.returns.first_key_value()?;
        let (bound, binding) = facts.direct_receipt_bindings.get(&producer)?;
        let root = self.cfg.points.first()?.scope;
        let point = self.cfg.points.get(returned.0)?;
        let CfgPointKind::ReturnOutput { output: 0, value_point, checked: false } = point.kind else { return None };
        let value = self.cfg.points.get(value_point.0)?;
        if point.scope != root || value.scope != root || *bound >= value_point || value_point >= returned {
            return None;
        }
        let root_block = self.sites.structure.root;
        let mut outputs = self.sites.structure.blocks[root_block.0].final_outputs();
        let terminal = outputs.next()?;
        if terminal.output != 0 || outputs.next().is_some() { return None; }
        let call = *facts.calls.get(&producer)?;
        let direct = matches!(&value.kind, CfgPointKind::Read { binding: read } if read == binding);
        (direct || self.named_terminal_producer(root_block, terminal.expression,
            &BTreeMap::from([(call.0, producer)]), &output.ty) == Some(producer))
            .then_some((call, terminal.expression))
    }

    fn exact_identity_formal(&self) -> Option<(usize, &ParameterSlot, &ReferenceBindingId)> {
        let facts = self.facts?;
        let [output] = self.sites.boundary.root_outputs.as_slice() else { return None };
        let parameters = &self.sites.boundary.parameters;
        if !self.is_monomorphic || output.output != 0
            || !matches!(output.ty, ScalarType::Struct(_))
        { return None; }
        let slot = parameters.iter().position(|parameter| parameter.ty == output.ty)?;
        let parameter = &parameters[slot];
        let formal = facts.formals.get(&slot)?;
        if parameters.iter().enumerate().any(|(index, parameter)|
            index != parameter.ordinal || (index != slot && !ordinary_value(&parameter.ty)))
            || !self.cfg.allocations.is_empty()
            || !facts.unsupported.is_empty() || facts.raw_invalid.is_some()
        {
            return None;
        }
        Some((slot, parameter, formal))
    }

    fn is_identity_parameter(binding: &ReferenceBindingId, formal: &ReferenceBindingId, parameters: &HashSet<ByteSpan>) -> bool {
        binding.kind == ReferenceBindingKind::Declared && binding.source == formal.source
            && binding.function_span == formal.function_span && binding.block_span == formal.block_span
            && parameters.contains(&binding.declaration_span)
    }

    pub(super) fn exact_identity_relay_slot(&self) -> Option<usize> {
        let (slot, parameter, formal) = self.exact_identity_formal()?;
        if !self.return_owners().eq([Some(OwnerSource::Formal(slot))]) { return None; }
        let parameters = self.sites.boundary.parameters.iter().map(|parameter| parameter.span).collect();
        let is_companion = |binding: &ReferenceBindingId|
            binding != formal && Self::is_identity_parameter(binding, formal, &parameters);
        let mut read = None;
        let mut moved = false;
        let mut returned = false;
        for (i, point) in self.cfg.points.iter().enumerate() {
            if self.cfg.points.get(i + 1).map_or(!point.successors.is_empty(), |next|
                point.successors.as_slice() != [next.id])
            {
                return None;
            }
            match &point.kind {
                CfgPointKind::Entry | CfgPointKind::ScopeEnter | CfgPointKind::ScopeExit | CfgPointKind::Return => {}
                CfgPointKind::Bind { binding } if binding == formal || is_companion(binding) => {}
                // A discarded lexical scalar read is not an effect of the relay.
                CfgPointKind::Read { binding } if !moved && is_companion(binding) => {}
                CfgPointKind::Read { binding } if binding == formal && read.is_none() => read = Some(point.id),
                CfgPointKind::Move { place, owner, ty } if read.is_some() && !moved
                    && owner == formal && place.binding == *formal && place.projections.is_empty()
                    && *ty == parameter.ty => moved = true,
                CfgPointKind::ReturnOutput { output: 0, value_point, checked: false }
                    if moved && !returned && read == Some(*value_point) => returned = true,
                _ => return None,
            }
        }
        returned.then_some(slot)
    }

    // A pure tail wrapper is only a *dependency*, never a proof leaf.
    // It keeps the same nominal owner and makes one checked direct call.
    fn exact_identity_relay_dependency(&self) -> Option<(usize, CfgPointId, usize)> {
        let (slot, parameter, formal) = self.exact_identity_formal()?;
        let facts = self.facts?;
        let structure = &self.sites.structure;
        let [item] = structure.blocks.get(structure.root.0)?.items.as_slice() else { return None };
        let BlockItemKind::FinalOutput(output) = &item.kind else { return None };
        let signature = self.sites.checked_call_signatures.get(&output.expression)?;
        let [returned] = signature.outputs.outputs.as_slice() else { return None };
        if output.output != 0 || returned.ty != parameter.ty
            || structure.checked_types.expressions.get(&output.expression) != Some(&parameter.ty)
        { return None; }
        let points = &self.cfg.points;
        let scope = points.first()?.scope;
        let next = |id| points.get(linear_successor(points, id)?.0).filter(|point| point.scope == scope);
        let mut first = points.first()?;
        // Traverse the authored prologue, not a fixed arity budget. A
        // repeated or foreign binder cannot authenticate a formal.
        let parameters = self.sites.boundary.parameters.iter().map(|parameter| parameter.span).collect();
        let mut declared = HashSet::new();
        loop {
            match &first.kind {
                CfgPointKind::Entry | CfgPointKind::ScopeEnter => {}
                CfgPointKind::Bind { binding } if Self::is_identity_parameter(binding, formal, &parameters) =>
                    if !declared.insert(binding.declaration_span) { return None; },
                _ => break,
            }
            let successor = next(first.id)?;
            if successor.id <= first.id { return None; }
            first = successor;
        }
        let (call, target_slot, moved) = exact_owning_call_arguments(
            points, first, scope, self.sites, output.expression, &signature.parameters, formal, &parameter.ty,
        )?;
        let returned = next(call.id)?;
        let exit = next(returned.id)?;
        let end = points.get(linear_successor(points, exit.id)?.0)?;
        if call.scope != scope || facts.calls.len() != 1
            || facts.calls.get(&call.id) != Some(&output.expression)
            || call.source_span.range != self.sites.occurrences.get(output.expression.0)?.span
            || !facts.inputs.get(&(call.id, output.expression.0, target_slot, ArgumentProvenance::WholeMove(moved)))?
                .iter().copied().eq([Some(InputOrigin::ConditionalFormal(slot))])
            || !self.return_owners().eq([Some(OwnerSource::Call(call.id))])
            || !matches!(returned.kind, CfgPointKind::ReturnOutput { output: 0, value_point, checked: false }
                if value_point == call.id)
            || !matches!(exit.kind, CfgPointKind::ScopeExit)
            || !matches!(end.kind, CfgPointKind::Return) || !end.successors.is_empty()
        { return None; }
        Some((slot, call.id, target_slot))
    }

    fn return_owners(&self) -> impl Iterator<Item = Option<OwnerSource>> + '_ {
        let lane = self.mixed_result_lanes().map(|lanes| lanes.owner);
        self.facts.into_iter().flat_map(move |facts| facts.return_owners(self.cfg, lane))
    }
}

fn target_body(
    bodies: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    cfg: &ScalarReferenceCfg,
    point: CfgPointId,
) -> Option<BodyKey> {
    let CfgPointKind::Call {
        output: 0,
        target: ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete },
        ..
    } = &cfg.points.get(point.0)?.kind else {
        return None;
    };
    let &(module, item) = bodies.get(&(source, *declaration_span))?;
    Some((module, item, match concrete {
        ConcreteCallSelection::Declaration => None,
        ConcreteCallSelection::Overload(selection) => Some(selection.arm_index),
    }))
}

fn prove_read_views(
    root: (BodyKey, ReadSource),
    bodies: &BTreeMap<BodyKey, Body<'_>>,
    declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    proven: &mut BTreeSet<(BodyKey, ReadSource)>,
) -> Result<(), String> {
    if proven.contains(&root) {
        return Ok(());
    }
    let check_effects = matches!(root.1, ReadSource::Carrier(_));
    let mut pending = vec![root];
    let mut seen = BTreeSet::new();
    let mut previous = BTreeMap::<_, Vec<_>>::new();
    let mut loads = Vec::new();
    while let Some(node @ (key, source)) = pending.pop() {
        if proven.contains(&node) {
            loads.push(node);
            continue;
        }
        if !seen.insert(node) {
            continue;
        }
        let body = bodies.get(&key).ok_or_else(|| format!("missing ordinary raw read body {key:?}"))?;
        let facts = body.facts.ok_or_else(|| format!("missing ordinary raw read facts {key:?}"))?;
        let outputs = &body.sites.boundary.root_outputs;
        let supported_outputs = outputs.iter().all(|output| ordinary_value(&output.ty) || output.ty == ScalarType::Unit)
            || (checked_scalar_output(outputs)
                && (facts.independent_checked_result || facts.raw_read_forward_result));
        let observations = match source {
            ReadSource::Formal(slot) if facts.read_formals.contains(&slot) && supported_outputs => source,
            ReadSource::Owner(_) => source,
            ReadSource::Carrier(slot) if supported_outputs
                && facts.read_formal_fields.contains_key(&slot)
                && !facts.formal_unsupported.contains(&slot) => ReadSource::Owner(slot),
            _ => return Err(format!("unproved ordinary raw read formal {source:?} at {key:?} in {:?}", body.source)),
        };
        if !body.is_monomorphic {
            return Err(format!("unproved ordinary raw read formal {source:?} at {key:?} in {:?}", body.source));
        }
        if let Some(point) = facts.read_invalid.get(&observations) {
            return Err(format!("unproved ordinary raw read use at {point:?} for {source:?} in {:?}", body.source));
        }
        if facts.read_loads.contains(&observations) {
            loads.push(node);
        }
        let raw_edges = facts.read_edges.get(&observations);
        let carrier_edge = match (source, facts.formal_forward) {
            (ReadSource::Carrier(source_slot), Some((formal, point, _, destination_slot)))
                if formal == source_slot => Some((point, destination_slot)),
            _ => None,
        };
        if check_effects && (!body.cfg.allocations.is_empty()
            || !body.sites.allocation_length_call_targets.is_empty()
            || body.cfg.points.iter().any(|call| {
                if matches!(&call.kind, CfgPointKind::Release { .. } | CfgPointKind::Invalidate { .. }
                    | CfgPointKind::AssignThrough { .. })
                {
                    return true;
                }
                let CfgPointKind::Call { output: 0, target, .. } = &call.kind else { return false };
                match target {
                    ResolvedCallTarget::Core(operation) => !matches!(operation,
                        CoreOperationId::Load | CoreOperationId::Offset | CoreOperationId::IntTrunc
                        | CoreOperationId::IntExtend | CoreOperationId::UintToFloat
                        | CoreOperationId::SintToFloat | CoreOperationId::FloatToSintTrunc
                        | CoreOperationId::FloatToUintTrunc | CoreOperationId::FloatTrunc
                        | CoreOperationId::FloatExtend | CoreOperationId::Bitcast),
                    ResolvedCallTarget::ModuleCallable { .. } => {
                        !carrier_edge.is_some_and(|(point, _)| point == call.id)
                            && !raw_edges.is_some_and(|edges| edges.range((call.id, 0)..=(call.id, usize::MAX)).next().is_some())
                            && !target_body(declarations, body.cfg, call.id)
                                .and_then(|target| bodies.get(&target))
                                .is_some_and(|callee| callee.is_monomorphic
                                    && callee.cfg.allocations.is_empty()
                                    && callee.sites.allocation_length_call_targets.is_empty()
                                    && callee.facts.is_some_and(|facts| facts.returning_leaf))
                    }
                    _ => true,
                }
            })) {
            return Err(format!("unproved effect in passive reader {source:?} at {key:?} in {:?}", body.source));
        }
        if let Some(edges) = raw_edges {
            for &(point, slot) in edges {
                let target = target_body(declarations, body.cfg, point)
                    .ok_or_else(|| format!("unbound ordinary raw read call at {point:?} in {:?}", body.source))?;
                let next = (target, ReadSource::Formal(slot));
                previous.entry(next).or_default().push(node);
                pending.push(next);
            }
        }
        if let (ReadSource::Carrier(source_slot), Some((point, destination_slot))) = (source, carrier_edge) {
            let target = target_body(declarations, body.cfg, point)
                .and_then(|target| bodies.get(&target).map(|callee| (target, callee)))
                .filter(|(_, callee)| callee.is_monomorphic && callee.facts.is_some_and(|callee_facts| {
                    callee_facts.read_formal_fields.get(&destination_slot)
                        == facts.read_formal_fields.get(&source_slot)
                }))
                .map(|(target, _)| target)
                .ok_or_else(|| format!("unproved exact carrier forwarding at {point:?} in {:?}", body.source))?;
            let next = (target, ReadSource::Carrier(destination_slot));
            previous.entry(next).or_default().push(node);
            pending.push(next);
        }
    }
    let mut closed = BTreeSet::new();
    while let Some(node) = loads.pop() {
        if closed.insert(node) {
            if let Some(edges) = previous.remove(&node) {
                loads.extend(edges);
            }
        }
    }
    if let Some(&(key, source)) = seen.difference(&closed).next() {
        return Err(format!("ordinary raw read view has no proven load for {source:?} in {:?}", bodies[&key].source));
    }
    proven.extend(seen);
    Ok(())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct OrdinaryResultSite {
    pub(crate) caller: BodyKey,
    pub(crate) call: OccurrenceOrdinal,
}

enum OrdinaryResultCandidate {
    Unused,
    Direct(OrdinaryResultSite),
    Multiple(Vec<OrdinaryResultSite>),
    Refused,
}

impl OrdinaryResultCandidate {
    fn record(&mut self, site: Option<OrdinaryResultSite>, copy: bool) {
        let Some(site) = site else {
            *self = Self::Refused;
            return;
        };
        match self {
            Self::Unused => *self = Self::Direct(site),
            Self::Direct(first) if copy => *self = Self::Multiple(vec![*first, site]),
            Self::Direct(_) => *self = Self::Refused,
            Self::Multiple(sites) => sites.push(site),
            Self::Refused => {}
        }
    }

    fn sites(&self) -> &[OrdinaryResultSite] {
        match self {
            Self::Direct(site) => std::slice::from_ref(site),
            Self::Multiple(sites) => sites,
            Self::Unused | Self::Refused => &[],
        }
    }
}

fn ordinary_result_literal(expression: &ScalarExpression) -> bool {
    let ScalarExpression::StructLiteral { fields, .. } = expression else { return false };
    fields.iter().all(|field| matches!(&field.value,
        ScalarExpression::Integer { .. } | ScalarExpression::Float { .. }
        | ScalarExpression::Boolean { .. } | ScalarExpression::Char { .. }))
}

fn live_ordinary_result_storage(block: &ScalarBlock, ty: &ScalarType, root: bool) -> bool {
    if block.final_output_values.len() != 1 || block.unsafe_context {
        return false;
    }
    match block.items.as_slice() {
        [ScalarBlockItem::Expression(ScalarExpression::If { condition, then_branch, else_branch, .. })] => {
            matches!(condition.as_ref(), ScalarExpression::Name { .. } | ScalarExpression::Boolean { .. })
                && live_ordinary_result_storage(then_branch, ty, false)
                && live_ordinary_result_storage(else_branch, ty, false)
        }
        [ScalarBlockItem::Expression(expression)] => root && ordinary_result_literal(expression),
        [ScalarBlockItem::LocalBinding(binding), ScalarBlockItem::Expression(ScalarExpression::Name { name, .. })] => {
            !binding.is_allocation
                && matches!(binding.receivers.as_slice(), [receiver] if receiver.name == *name && receiver.ty == *ty)
                && ordinary_result_literal(&binding.value)
        }
        _ => false,
    }
}

fn ordinary_scalar_parameter_result(
    source: &SourceIdentity,
    function: &ScalarFunction,
    sites: &FunctionCallSites,
    structure: &ScalarStruct,
) -> bool {
    if structure.copy_policy != CopyPolicy::Copy || function.body.unsafe_context
        || sites.boundary.parameters.is_empty()
    {
        return false;
    }
    let [ScalarBlockItem::Expression(ScalarExpression::StructLiteral { fields, .. })] =
        function.body.items.as_slice() else { return false };
    let PlainNameFacts::Prepared(names) = &sites.plain_names else { return false };
    let root = OccurrenceParent::Block(sites.structure.root);
    let Some(OccurrenceNode::Expression(value)) = sites.structure.edges.get(&(
        root, OccurrenceEdge::FinalOutput { item: 0, output: 0 },
    )) else { return false };
    let parameter_types: HashMap<_, _> = sites.boundary.parameters.iter()
        .map(|parameter| (parameter.span, &parameter.ty))
        .collect();
    if parameter_types.len() != sites.boundary.parameters.len() {
        return false;
    }
    fields.iter().enumerate().all(|(position, field)| {
        match &field.value {
            ScalarExpression::Integer { .. } | ScalarExpression::Float { .. }
            | ScalarExpression::Boolean { .. } | ScalarExpression::Char { .. } => true,
            ScalarExpression::Name { .. } => {
                let Some(OccurrenceNode::Expression(ordinal)) = sites.structure.edges.get(&(
                    OccurrenceParent::Expression(*value), OccurrenceEdge::AggregateField(position),
                )) else { return false };
                let Some(field_id) = sites.structure.literal_fields.get(ordinal) else { return false };
                let Some(declared) = structure.fields.get(field_id.index)
                    .filter(|declared| &declared.id == field_id) else { return false };
                let Some(PlainNameIdentity::Lexical(binding)) = names.get(ordinal) else { return false };
                &binding.source == source
                    && binding.function_span == function.span
                    && matches!(binding.kind, ReferenceBindingKind::Declared)
                    && sites.structure.checked_types.expressions.get(ordinal) == Some(&declared.ty)
                    && parameter_types.get(&binding.declaration_span) == Some(&&declared.ty)
            }
            _ => false,
        }
    })
}

fn local_struct<'a>(structs: &'a [ScalarStruct], id: &ScalarStructId) -> Option<&'a ScalarStruct> {
    structs.get(id.index).filter(|structure| &structure.id == id)
}

fn nested_copy_local_result(
    block: &ScalarBlock,
    ty: &ScalarType,
    structs: &[ScalarStruct],
    visited: &mut HashMap<ScalarStructId, bool>,
) -> bool {
    fn literal(expression: &ScalarExpression) -> bool {
        match expression {
            ScalarExpression::StructLiteral { fields, .. } =>
                fields.iter().all(|field| literal(&field.value)),
            ScalarExpression::Integer { .. } | ScalarExpression::Float { .. }
            | ScalarExpression::Boolean { .. } | ScalarExpression::Char { .. } => true,
            _ => false,
        }
    }

    fn data(
        ty: &ScalarType,
        structs: &[ScalarStruct],
        seen: &mut HashMap<ScalarStructId, bool>,
    ) -> bool {
        if ordinary_value(ty) {
            return true;
        }
        let ScalarType::Struct(id) = ty else { return false };
        let Some(structure) = local_struct(structs, id) else {
            return false;
        };
        if let Some(&accepted) = seen.get(id) {
            return accepted;
        }
        if structure.copy_policy != CopyPolicy::Copy {
            return false;
        }
        seen.insert(id.clone(), false);
        let accepted = structure.fields.iter().all(|field| data(&field.ty, structs, seen));
        seen.insert(id.clone(), accepted);
        accepted
    }

    if block.unsafe_context || block.final_output_values.len() != 1 {
        return false;
    }
    let [ScalarBlockItem::LocalBinding(binding), ScalarBlockItem::Expression(ScalarExpression::Name { name, .. })] =
        block.items.as_slice() else { return false };
    !binding.is_allocation
        && matches!(binding.receivers.as_slice(), [receiver] if receiver.name == *name && receiver.ty == *ty)
        && matches!(&binding.value, ScalarExpression::StructLiteral { .. })
        && literal(&binding.value)
        && data(ty, structs, visited)
}

fn ordinary_result_read_root(expression: &ScalarExpression) -> Option<&str> {
    match expression {
        ScalarExpression::Member { receiver, .. } => Some(receiver),
        ScalarExpression::IndexedRead { place, .. } => {
            let mut base = place;
            let mut projections = 0;
            while let ScalarPlace::Field { base: parent, field: ScalarFieldReference::Resolved(_), .. } = base {
                projections += 1;
                base = parent;
            }
            match base {
                ScalarPlace::Name { name, .. } if projections >= 2 => Some(name),
                _ => None,
            }
        }
        _ => None,
    }
}

fn scalar_only_ordinary_result_use(
    function: &ScalarFunction,
    sites: &FunctionCallSites,
    call: OccurrenceOrdinal,
) -> bool {
    let ScalarType::Callable { parameters, outputs } = &function.signature else { return false };
    if !parameters.iter().all(ordinary_value)
        || !matches!(outputs.outputs.as_slice(), [output] if ordinary_value(&output.ty))
        || function.body.unsafe_context
        || function.body.final_output_values.len() != 1
    {
        return false;
    }
    let [ScalarBlockItem::LocalBinding(binding), ScalarBlockItem::Expression(expression)] =
        function.body.items.as_slice() else { return false };
    let Some(receiver) = ordinary_result_read_root(expression) else { return false };
    !binding.is_allocation
        && matches!(binding.receivers.as_slice(), [value] if value.name == receiver && matches!(value.ty, ScalarType::Struct(_)))
        && matches!(binding.value, ScalarExpression::Call { .. })
        && sites.structure.edges.get(&(
            OccurrenceParent::Block(sites.structure.root),
            OccurrenceEdge::BindingRoot { item: 0, output: 0 },
        )) == Some(&OccurrenceNode::Expression(call))
}

fn ordinary_snapshot_call_type(
    signatures: &HashMap<OccurrenceOrdinal, CheckedCallSignature>,
    call: OccurrenceOrdinal,
) -> Option<&ScalarType> {
    let signature = signatures.get(&call)?;
    let [output] = signature.outputs.outputs.as_slice() else { return None };
    matches!(output.ty, ScalarType::Struct(_)).then_some(&output.ty)
}

fn ordinary_projection_receivers(sites: &FunctionCallSites) -> HashSet<OccurrenceOrdinal> {
    sites.structure.value_fields.iter().filter_map(|(projection, field)| {
        let Some(OccurrenceNode::Expression(receiver)) = sites.structure.edges.get(&(
            OccurrenceParent::Expression(*projection), OccurrenceEdge::ValueFieldReceiver,
        )) else { return None };
        match ordinary_snapshot_call_type(&sites.checked_call_signatures, *receiver) {
            Some(ScalarType::Struct(id)) if id == &field.structure => Some(*receiver),
            _ => None,
        }
    }).collect()
}

fn ordinary_snapshot_startup_sites(
    topology: &ModuleInitializationTopology,
) -> HashMap<OccurrenceOrdinal, ByteSpan> {
    let Some(root) = topology.structure.blocks.get(topology.structure.root.0) else {
        return HashMap::new();
    };
    root.items.iter().filter_map(|item| {
        let BlockItemKind::Binding(binding) = &item.kind else { return None };
        let BindingInitialization::Outputs(outputs) = &binding.initialization else { return None };
        let [receiver] = binding.receivers() else { return None };
        (outputs.secondary.is_empty()
            && ordinary_snapshot_call_type(&topology.checked_call_signatures, outputs.primary)
                == Some(&receiver.ty))
            .then_some((outputs.primary, receiver.span))
    }).collect()
}

fn ordinary_snapshot_pair(
    sites: &FunctionCallSites,
    expression: OccurrenceOrdinal,
    ty: &ScalarType,
) -> Option<(OccurrenceOrdinal, OccurrenceOrdinal)> {
    let ConditionalRegion::Value { then_block, else_block, .. } = sites.conditionals.get(&expression)?
        else { return None };
    let arm = |block: &BlockOrdinal| {
        let region = sites.structure.blocks.get(block.0)?;
        let [item] = region.items.as_slice() else { return None };
        let BlockItemKind::FinalOutput(output) = &item.kind else { return None };
        (output.output == 0
            && ordinary_snapshot_call_type(&sites.checked_call_signatures, output.expression) == Some(ty))
            .then_some(output.expression)
    };
    Some((arm(then_block)?, arm(else_block)?))
}

fn ordinary_snapshot_assignment_sites(
    sites: &FunctionCallSites,
) -> HashMap<OccurrenceOrdinal, OccurrenceOrdinal> {
    let mut pairs = HashMap::new();
    for group in sites.assignments.values() {
        let [rhs] = group.rhs_evaluations().as_slice() else { continue };
        let [slot] = group.destinations().as_slice() else { continue };
        let AssignmentReplacement::Resolved(ty @ ScalarType::Struct(_)) = &slot.replacement else {
            continue;
        };
        if !group.projected_outputs().as_slice().is_empty() {
            continue;
        }
        if let Some((left, right)) = ordinary_snapshot_pair(sites, rhs.expression, ty) {
            pairs.insert(left, right);
            pairs.insert(right, left);
        }
    }
    pairs
}

fn ordinary_snapshot_binding_sites(
    sites: &FunctionCallSites,
) -> HashMap<OccurrenceOrdinal, OccurrenceOrdinal> {
    let mut pairs = HashMap::new();
    for item in sites.structure.blocks.iter().flat_map(|block| &block.items) {
        let BlockItemKind::Binding(binding) = &item.kind else { continue };
        let BindingInitialization::Outputs(outputs) = &binding.initialization else { continue };
        let [receiver] = binding.receivers() else { continue };
        if !outputs.secondary.is_empty() || !matches!(receiver.ty, ScalarType::Struct(_)) {
            continue;
        }
        if let Some((left, right)) = ordinary_snapshot_pair(sites, outputs.primary, &receiver.ty) {
            pairs.insert(left, right);
            pairs.insert(right, left);
        }
    }
    pairs
}

pub(in crate::scalar) fn ordinary_snapshot_copy<'a>(
    ty: &ScalarType,
    lookup: &dyn Fn(&ScalarStructId) -> Option<&'a ScalarStruct>,
    copy: &mut HashMap<ScalarStructId, bool>,
) -> bool {
    if ordinary_value(ty) { return true }
    let ScalarType::Struct(id) = ty else { return false };
    if let Some(&proof) = copy.get(id) { return proof }
    let Some(definition) = lookup(id) else { return false };
    if definition.copy_policy != CopyPolicy::Copy { return false }
    copy.insert(id.clone(), false);
    let proof = definition.fields.iter().all(|field| ordinary_snapshot_copy(&field.ty, lookup, copy));
    copy.insert(id.clone(), proof);
    proof
}

/// Byte-stored nominal rows may impose linear value moves without
/// containing any nested allocation, reference, raw pointer or destructor.
pub(in crate::scalar) fn ordinary_inline_row<'a>(
    ty: &ScalarType, lookup: &dyn Fn(&ScalarStructId) -> Option<&'a ScalarStruct>,
) -> bool {
    let mut todo = vec![ty];
    let mut seen = BTreeSet::new();
    while let Some(ty) = todo.pop() {
        if ordinary_value(ty) { continue; }
        let ScalarType::Struct(id) = ty else { return false; };
        if !seen.insert(id) { continue; }
        let Some(row) = lookup(id) else { return false; };
        if !matches!(row.copy_policy, CopyPolicy::Copy | CopyPolicy::Move) { return false; }
        todo.extend(row.fields.iter().map(|field| &field.ty));
    }
    true
}

fn ordinary_snapshot_constructor<'a>(
    source: &SourceIdentity,
    function: &ScalarFunction,
    sites: &FunctionCallSites,
    ty: &ScalarType,
    lookup: &dyn Fn(&ScalarStructId) -> Option<&'a ScalarStruct>,
    copy: &mut HashMap<ScalarStructId, bool>,
) -> bool {
    fn value(expression: &ScalarExpression, ordinal: OccurrenceOrdinal, sites: &FunctionCallSites,
        names: &HashMap<OccurrenceOrdinal, PlainNameIdentity>,
    ) -> bool {
        match expression {
            ScalarExpression::StructLiteral { fields, .. } => fields.iter().enumerate().all(|(position, field)| {
                matches!(sites.structure.edges.get(&(OccurrenceParent::Expression(ordinal),
                    OccurrenceEdge::AggregateField(position))),
                    Some(OccurrenceNode::Expression(nested))
                    if sites.structure.literal_fields.contains_key(nested) && value(&field.value, *nested, sites, names))
            }),
            ScalarExpression::Name { .. } =>
                matches!(names.get(&ordinal), Some(PlainNameIdentity::ModuleValue(_))),
            ScalarExpression::Integer { .. } | ScalarExpression::Float { .. }
            | ScalarExpression::Boolean { .. } | ScalarExpression::Char { .. } => true,
            _ => false,
        }
    }

    let [ScalarBlockItem::LocalBinding(binding), ScalarBlockItem::Expression(ScalarExpression::Name { .. })] =
        function.body.items.as_slice() else { return false };
    let [receiver] = binding.receivers.as_slice() else { return false };
    if function.body.unsafe_context || binding.is_allocation || receiver.ty != *ty
        || !matches!(binding.value, ScalarExpression::StructLiteral { .. }) || !ordinary_snapshot_copy(ty, lookup, copy) {
        return false;
    }
    let PlainNameFacts::Prepared(names) = &sites.plain_names else { return false };
    let root = OccurrenceParent::Block(sites.structure.root);
    let Some(OccurrenceNode::Expression(initial)) = sites.structure.edges.get(&(
        root, OccurrenceEdge::BindingRoot { item: 0, output: 0 },
    )) else { return false };
    let Some(OccurrenceNode::Expression(result)) = sites.structure.edges.get(&(
        root, OccurrenceEdge::FinalOutput { item: 1, output: 0 },
    )) else { return false };
    matches!(names.get(result), Some(PlainNameIdentity::Lexical(id))
        if &id.source == source && id.declaration_span == receiver.name_span)
        && value(&binding.value, *initial, sites, names)
}

fn ordinary_indexed_inputs(
    sites: &FunctionCallSites,
) -> Option<(&ParameterSlot, &HashMap<OccurrenceOrdinal, PlainNameIdentity>)> {
    let [parameter] = sites.boundary.parameters.as_slice() else { return None };
    if parameter.ordinal != 0 || parameter.ty != ScalarType::U64 {
        return None;
    }
    let PlainNameFacts::Prepared(names) = &sites.plain_names else { return None };
    Some((parameter, names))
}

fn ordinary_indexed_leaf<'a>(
    source: &SourceIdentity,
    block: &ScalarBlock,
    block_ordinal: BlockOrdinal,
    sites: &'a FunctionCallSites,
    ty: &ScalarType,
    parameter: &ParameterSlot,
    names: &HashMap<OccurrenceOrdinal, PlainNameIdentity>,
) -> Option<ClosedIndexedSnapshot<&'a SourceSpan>> {
    let [ScalarBlockItem::Expression(ScalarExpression::IndexedRead { place, .. })] =
        block.items.as_slice() else { return None };
    let ScalarPlace::Index { base, index, .. } = place else { return None };
    if block.unsafe_context || block.final_output_values.len() != 1
        || !matches!(base.as_ref(), ScalarPlace::Name { .. })
        || !matches!(index.as_ref(), ScalarExpression::Name { .. }) {
        return None;
    }
    let root = OccurrenceParent::Block(block_ordinal);
    let Some(OccurrenceNode::Expression(value)) =
        sites.structure.edges.get(&(root, OccurrenceEdge::FinalOutput { item: 0, output: 0 }))
        else { return None };
    let Some(OccurrenceNode::Place(place)) = sites.structure.edges.get(&(
        OccurrenceParent::Expression(*value), OccurrenceEdge::ExpressionPlace))
        else { return None };
    let parent = OccurrenceParent::Place(*place);
    let Some(OccurrenceNode::Place(base)) =
        sites.structure.edges.get(&(parent, OccurrenceEdge::PlaceBase)) else { return None };
    let Some(OccurrenceNode::Expression(index)) =
        sites.structure.edges.get(&(parent, OccurrenceEdge::PlaceIndex)) else { return None };
    let Some(NamedPlaceRootIdentity::ModuleValue(storage)) = sites.prepared_named_place_root(*base)
        else { return None };
    let Some(ScalarType::Array { element, length, .. }) = sites.structure.checked_types.places.get(base)
        else { return None };
    if &storage.source != source || element.as_ref() != ty || *length == 0
        || !matches!(names.get(index), Some(PlainNameIdentity::Lexical(id))
            if &id.source == source && id.declaration_span == parameter.span)
    {
        return None;
    }
    Some(ClosedIndexedSnapshot {
        value: value.0, place: place.0, base: base.0, index: index.0,
        storage, length: *length,
    })
}

fn ordinary_indexed_snapshot<'a>(
    source: &SourceIdentity,
    function: &ScalarFunction,
    sites: &FunctionCallSites,
    ty: &ScalarType,
    lookup: &dyn Fn(&ScalarStructId) -> Option<&'a ScalarStruct>,
    copy: &mut HashMap<ScalarStructId, bool>,
) -> Option<ClosedIndexedSnapshot> {
    let (parameter, names) = ordinary_indexed_inputs(sites)?;
    let witness = ordinary_indexed_leaf(source, &function.body, sites.structure.root, sites, ty, parameter, names)?;
    ordinary_snapshot_copy(ty, lookup, copy).then(|| witness.into_owned())
}

fn ordinary_terminal_indexed_snapshot(
    source: &SourceIdentity,
    function: &ScalarFunction,
    sites: &FunctionCallSites,
    ty: &ScalarType,
    structs: &[ScalarStruct],
    copy: &mut HashMap<ScalarStructId, bool>,
) -> Option<[ClosedIndexedSnapshot; 2]> {
    let [ScalarBlockItem::Expression(ScalarExpression::If {
        condition, then_branch, else_branch, ..
    })] = function.body.items.as_slice() else { return None };
    if function.body.unsafe_context || function.body.final_output_values.len() != 1 {
        return None;
    }
    let root = OccurrenceParent::Block(sites.structure.root);
    let Some(OccurrenceNode::Expression(terminal)) = sites.structure.edges.get(&(
        root, OccurrenceEdge::FinalOutput { item: 0, output: 0 },
    )) else { return None };
    let ConditionalRegion::Value { condition: condition_id, then_block, else_block, .. } =
        sites.conditionals.get(terminal)? else { return None };
    if sites.structure.checked_types.expressions.get(condition_id) != Some(&ScalarType::Bool) {
        return None;
    }
    let (parameter, names) = ordinary_indexed_inputs(sites)?;
    let pure_scalar = |expression: &ScalarExpression, ordinal: OccurrenceOrdinal| {
        if !sites.structure.checked_types.expressions.get(&ordinal).is_some_and(ordinary_value) {
            return false;
        }
        match expression {
            ScalarExpression::Boolean { .. } | ScalarExpression::Integer { .. }
            | ScalarExpression::Char { .. } | ScalarExpression::Float { .. } => true,
            ScalarExpression::Name { .. } => match names.get(&ordinal) {
                Some(PlainNameIdentity::ModuleValue(storage)) => &storage.source == source,
                Some(PlainNameIdentity::Lexical(binding)) => &binding.source == source
                    && binding.function_span == function.span
                    && parameter.span == binding.declaration_span,
                _ => false,
            },
            _ => false,
        }
    };
    if let ScalarExpression::Binary {
        operator: BinaryOperator::Equal | BinaryOperator::NotEqual,
        left,
        right,
        ..
    } = condition.as_ref() {
        let parent = OccurrenceParent::Expression(*condition_id);
        for (operand, edge) in [(left, OccurrenceEdge::BinaryLeft), (right, OccurrenceEdge::BinaryRight)] {
            let Some(OccurrenceNode::Expression(ordinal)) = sites.structure.edges.get(&(parent, edge))
                else { return None };
            if !pure_scalar(operand, *ordinal) { return None }
        }
    } else if !pure_scalar(condition, *condition_id) {
        return None;
    }
    let then_witness = ordinary_indexed_leaf(source, then_branch, *then_block, sites, ty, parameter, names)?;
    let else_witness = ordinary_indexed_leaf(source, else_branch, *else_block, sites, ty, parameter, names)?;
    let lookup = |id: &ScalarStructId| local_struct(structs, id);
    ordinary_snapshot_copy(ty, &lookup, copy).then(|| [then_witness.into_owned(), else_witness.into_owned()])
}

#[derive(Clone, Copy)]
enum SnapshotUse {
    Startup { module: usize, ordinal: OccurrenceOrdinal, storage: ByteSpan },
    Arm { caller: BodyKey, ordinal: OccurrenceOrdinal, peer: BodyKey },
}

#[derive(Default)]
struct OrdinaryCohorts {
    private: BTreeMap<BodyKey, (OrdinaryResultCandidate, bool)>,
    transport_uses: HashMap<BodyKey, Option<Vec<(BodyKey, usize)>>>,
    checked_length_uses: BTreeSet<(BodyKey, usize)>,
    allow_disjoint_scalar_local_calls: bool,
    allow_authored_transport_candidates: bool,
    namespace: BTreeMap<BodyKey, Vec<SnapshotUse>>,
    indexed: BTreeMap<BodyKey, ClosedIndexedSnapshot>,
    terminal_indexed: BTreeMap<BodyKey, [ClosedIndexedSnapshot; 2]>,
    refused: HashSet<BodyKey>,
    local_copy_visited: HashMap<ScalarStructId, bool>,
    copy: HashMap<ScalarStructId, bool>,
}

impl OrdinaryCohorts {
    fn seed<'a>(
        &mut self,
        key: BodyKey,
        monomorphic: bool,
        source: &SourceIdentity,
        function: &ScalarFunction,
        structs: &[ScalarStruct],
        sites: &FunctionCallSites,
        lookup: Option<&dyn Fn(&ScalarStructId) -> Option<&'a ScalarStruct>>,
    ) {
        if !monomorphic || key.2.is_some()
            || !function.generic_parameters.is_empty() || !function.overload_arms.is_empty() {
            return;
        }
        let ScalarType::Callable { parameters, outputs } = &function.signature else { return };
        let [ScalarOutput { ty: ty @ ScalarType::Struct(id), .. }] = outputs.outputs.as_slice() else { return };
        if !matches!(function.body.final_output_values.as_slice(), [output] if output.ty == *ty)
            || !parameters.iter().all(ordinary_value) {
            return;
        }
        if crate::scalar::typecheck::is_module_private_name(&function.name) {
            let Some(structure) = local_struct(structs, id) else { return };
            let existing = structure.fields.iter().all(|field| ordinary_value(&field.ty))
                && (live_ordinary_result_storage(&function.body, ty, true)
                    || ordinary_scalar_parameter_result(source, function, sites, structure));
            if existing || nested_copy_local_result(&function.body, ty, structs, &mut self.local_copy_visited) {
                self.private.insert(key, (OrdinaryResultCandidate::Unused, structure.copy_policy == CopyPolicy::Copy));
            } else if let Some(witnesses) =
                ordinary_terminal_indexed_snapshot(source, function, sites, ty, structs, &mut self.local_copy_visited)
            {
                self.private.insert(key, (OrdinaryResultCandidate::Unused, structure.copy_policy == CopyPolicy::Copy));
                self.terminal_indexed.insert(key, witnesses);
            }
        } else if let Some(lookup) = lookup {
            if ordinary_snapshot_constructor(source, function, sites, ty, lookup, &mut self.copy) {
                self.namespace.insert(key, Vec::new());
            } else if let Some(proof) = ordinary_indexed_snapshot(source, function, sites, ty, lookup, &mut self.copy) {
                self.namespace.insert(key, Vec::new());
                self.indexed.insert(key, proof);
            }
        }
    }

    fn record_transport_use(&mut self, target: BodyKey, use_site: Option<(BodyKey, usize)>) {
        if let Some(record) = self.transport_uses.get_mut(&target) {
            match (record.as_mut(), use_site) {
                (Some(uses), Some(site)) => uses.push(site),
                (_, None) => *record = None,
                (None, Some(_)) => {}
            }
        }
    }

    fn seal_array_descriptors(&self, result: &mut ClosedAggregates) {
        for (&target, uses) in &self.transport_uses {
            let Some(uses) = uses.as_ref().filter(|uses| !uses.is_empty()) else { continue };
            if !matches!(result.bodies.get(&target).and_then(|plan| plan.literal_array),
                Some(ClosedLiteralArray::FreshLeaf { .. }))
                || uses.iter().any(|&(caller, ordinal)| !result.bodies.get(&caller)
                    .and_then(|plan| plan.literal_array)
                    .is_some_and(|route| matches!(route, ClosedLiteralArray::Replacement { call, unit, .. }
                        if call == ordinal || unit.and_then(|unit| unit.other_writer)
                            .is_some_and(|writer| writer.call == ordinal))))
            {
                continue;
            }
            result.bodies.get_mut(&target).expect("proved descriptor producer").array_descriptor_return = true;
            for &(caller, ordinal) in uses {
                result.bodies.get_mut(&caller).expect("proved descriptor receiver").array_descriptor_calls.insert(ordinal);
            }
        }
    }

    fn record(&mut self, target: BodyKey, site: Option<OrdinaryResultSite>) {
        if let Some((candidate, copy)) = self.private.get_mut(&target) {
            candidate.record(site, *copy);
        }
        if self.namespace.contains_key(&target) {
            self.refused.insert(target);
        }
    }

    fn census<'a>(
        &mut self,
        reservations: &AggregateReservations,
        module_at: &impl Fn(usize) -> Option<ModuleInput<'a>>,
        declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    ) {
        if (!self.private.is_empty() || !self.namespace.is_empty() || !self.transport_uses.is_empty())
            && self.collect_uses(reservations, module_at, declarations).is_none()
        {
            self.transport_uses.clear();
            self.private.clear();
            self.namespace.clear();
            self.indexed.clear();
            self.terminal_indexed.clear();
        }
    }

    fn collect_uses<'a>(
        &mut self,
        reservations: &AggregateReservations,
        module_at: &impl Fn(usize) -> Option<ModuleInput<'a>>,
        declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    ) -> Option<()> {
        let selected = |source: &SourceIdentity, range| declarations.get(&(source, range)).map(|&(module, item)| (module, item, None));
        for (&caller @ (module, item, arm), &monomorphic) in &reservations.bodies {
            let input = module_at(module)?;
            let ScalarItem::Function(function) = input.items.get(item)? else { return None };
            let sites = input.calls.function_body(item, arm)?;
            if !matches!(&sites.plain_names, PlainNameFacts::Prepared(_))
                || sites.allocation_length_calls.iter().any(|ordinal| !sites.allocation_length_call_targets.contains_key(ordinal)) {
                return None;
            }
            for escape in &sites.callable_escapes {
                if let Some(target) = selected(&escape.source, escape.range) { self.record(target, None); self.record_transport_use(target, None); }
            }
            for (ordinal, target) in &sites.allocation_length_call_targets {
                match target {
                    ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete } => {
                        if let Some(target) = selected(source, *declaration_span) {
                            self.record(target, None);
                            let exact = matches!(concrete, ConcreteCallSelection::Declaration)
                                && self.checked_length_uses.contains(&(caller, ordinal.0));
                            self.record_transport_use(target, exact.then_some((caller, ordinal.0)));
                        }
                    }
                    ResolvedCallTarget::LocalCallable(_) | ResolvedCallTarget::CallableField { .. } => return None,
                    _ => {}
                }
            }
            let mut direct = HashMap::new();
            let mut projection_receivers = None;
            for occurrence in &sites.call_occurrences {
                let site = sites.sites.get(occurrence.site)?;
                match &site.target {
                    ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete } => {
                        let Some(target) = selected(source, *declaration_span) else { continue };
                        self.record_transport_use(target,
                            (monomorphic && (arm.is_none() || self.allow_authored_transport_candidates)
                                && matches!(concrete, ConcreteCallSelection::Declaration)
                                && !sites.declared_unsafe_calls.contains(&occurrence.ordinal.0))
                            .then_some((caller, occurrence.ordinal.0)));
                        if let Some((candidate, copy)) = self.private.get_mut(&target) {
                            let allowed = monomorphic && arm.is_none()
                                && function.generic_parameters.is_empty() && function.overload_arms.is_empty()
                                && matches!(concrete, ConcreteCallSelection::Declaration)
                                && ((!sites.structure.value_fields.is_empty() && projection_receivers
                                    .get_or_insert_with(|| ordinary_projection_receivers(sites)).contains(&occurrence.ordinal))
                                    || scalar_only_ordinary_result_use(function, sites, occurrence.ordinal));
                            candidate.record(allowed.then_some(OrdinaryResultSite { caller, call: occurrence.ordinal }), *copy);
                        }
                        if self.namespace.contains_key(&target) {
                            if !monomorphic || arm.is_some()
                                || !function.generic_parameters.is_empty() || !function.overload_arms.is_empty()
                                || !matches!(concrete, ConcreteCallSelection::Declaration)
                                || direct.insert(occurrence.ordinal, target).is_some() {
                                self.refused.insert(target);
                            }
                        }
                    }
                    // Private runtime-pair targets all require a checked
                    // array actual. An independently resolved ordinary
                    // scalar-only local call cannot name such a target;
                    // direct calls and callable values still contribute to
                    // the normal use/escape census independently.
                    ResolvedCallTarget::LocalCallable(_)
                        if self.allow_disjoint_scalar_local_calls
                            && !sites.declared_unsafe_calls.contains(&occurrence.ordinal.0)
                            && sites.checked_call_signatures.get(&occurrence.ordinal).is_some_and(|signature|
                                signature.parameters.iter().all(ordinary_value)
                                && matches!(signature.outputs.outputs.as_slice(), [output] if ordinary_value(&output.ty))) => {}
                    ResolvedCallTarget::LocalCallable(_) | ResolvedCallTarget::CallableField { .. } => return None,
                    _ => {}
                }
            }
            if direct.is_empty() { continue }
            let mut assignments = None;
            let mut bindings = None;
            for (&ordinal, &producer) in &direct {
                let indexed = self.indexed.contains_key(&producer);
                let pairs = if indexed {
                    bindings.get_or_insert_with(|| ordinary_snapshot_binding_sites(sites))
                } else {
                    assignments.get_or_insert_with(|| ordinary_snapshot_assignment_sites(sites))
                };
                let Some(&peer) = pairs.get(&ordinal).and_then(|peer| direct.get(peer))
                    .filter(|peer| self.indexed.contains_key(*peer) == indexed) else {
                    self.refused.insert(producer);
                    continue;
                };
                if caller == producer { self.refused.insert(producer); }
                self.namespace.get_mut(&producer)?.push(SnapshotUse::Arm { caller, ordinal, peer });
            }
        }
        for &module in &reservations.modules {
            let input = module_at(module)?;
            let region = &input.calls.initialization;
            let ModuleInitializationDetail::Occurrences(topology) = &region.detail else { return None };
            for escape in &topology.callable_escapes {
                if let Some(target) = selected(&escape.source, escape.range) { self.record(target, None); self.record_transport_use(target, None); }
            }
            let mut allowed = None;
            for &ordinal in &topology.calls {
                match region.call_target(ordinal) {
                    Some(ModuleInitializationCallTarget::Direct { declaration, concrete }) => {
                        let Some(target) = selected(&declaration.source, declaration.range) else { continue };
                        self.record_transport_use(target, None);
                        if let Some((candidate, copy)) = self.private.get_mut(&target) { candidate.record(None, *copy); }
                        if let Some(uses) = self.namespace.get_mut(&target) {
                            let storage = (matches!(concrete, ConcreteCallSelection::Declaration)
                                && !self.indexed.contains_key(&target))
                                .then(|| allowed.get_or_insert_with(|| ordinary_snapshot_startup_sites(topology)).get(&ordinal).copied())
                                .flatten();
                            if let Some(storage) = storage {
                                uses.push(SnapshotUse::Startup { module, ordinal, storage });
                            } else { self.refused.insert(target); }
                        }
                    }
                    Some(ModuleInitializationCallTarget::Generic { declaration, .. }) => {
                        if let Some(target) = selected(&declaration.source, declaration.range) { self.record(target, None); self.record_transport_use(target, None); }
                    }
                    Some(ModuleInitializationCallTarget::CallableBinding(_) | ModuleInitializationCallTarget::CallableField { .. })
                    | None => return None,
                    _ => {}
                }
            }
        }
        Some(())
    }

    fn install<'a>(
        mut self,
        module_at: &impl Fn(usize) -> Option<ModuleInput<'a>>,
        result: &mut ClosedAggregates,
    ) -> Result<(), String> {
        if self.private.is_empty() && self.namespace.is_empty() {
            return Ok(());
        }
        // Ownership plans take priority. Ordinary cohorts installed below may
        // share a body or initializer, but never the same canonical call site.
        let occupied_bodies = result.bodies.keys().copied().collect::<HashSet<_>>();
        let occupied_initializers = if self.namespace.is_empty() {
            HashSet::new()
        } else {
            result.initializers.keys().cloned().collect::<HashSet<_>>()
        };
        let declaration_at = |key: BodyKey| {
            let input = module_at(key.0)?;
            let ScalarItem::Function(function) = input.items.get(key.1)? else { return None };
            Some(SourceSpan::new(input.source.clone(), function.name_span))
        };
        let install_call = |result: &mut ClosedAggregates, caller, ordinal, declaration| {
            match result.bodies.entry(caller).or_default().ordinary_calls.entry(ordinal) {
                std::collections::btree_map::Entry::Vacant(site) => { site.insert(declaration); Ok(()) }
                std::collections::btree_map::Entry::Occupied(_) =>
                    Err("overlapping ordinary aggregate call occurrence".to_owned()),
            }
        };
        for (producer, (candidate, _)) in self.private {
            let sites = candidate.sites();
            let Some((last, earlier)) = sites.split_last() else { continue };
            if occupied_bodies.contains(&producer)
                || sites.iter().any(|site| producer == site.caller || occupied_bodies.contains(&site.caller))
            {
                continue;
            }
            let Some(declaration) = declaration_at(producer) else { continue };
            let producer_plan = result.bodies.entry(producer).or_default();
            producer_plan.ordinary_result = true;
            producer_plan.terminal_indexed = self.terminal_indexed.remove(&producer).map(Box::new);
            for site in earlier {
                install_call(result, site.caller, site.call.0, declaration.clone())?;
            }
            install_call(result, last.caller, last.call.0, declaration)?;
        }
        let mut dependent = HashMap::<BodyKey, Vec<BodyKey>>::new();
        for (&producer, uses) in &self.namespace {
            let mut crosses_module = false;
            for site in uses {
                match site {
                    SnapshotUse::Startup { module, .. } => {
                        crosses_module |= *module != producer.0;
                        if module_at(*module).is_none_or(|input| occupied_initializers.contains(input.source)) {
                            self.refused.insert(producer);
                        }
                    }
                    SnapshotUse::Arm { caller, peer, .. } => {
                        crosses_module |= caller.0 != producer.0;
                        if occupied_bodies.contains(caller) { self.refused.insert(producer); }
                        dependent.entry(*peer).or_default().push(producer);
                    }
                }
            }
            if !crosses_module || occupied_bodies.contains(&producer) {
                self.refused.insert(producer);
            }
        }
        let mut pending = self.refused.iter().copied().collect::<Vec<_>>();
        while let Some(rejected) = pending.pop() {
            if let Some(users) = dependent.remove(&rejected) {
                pending.extend(users.into_iter().filter(|key| self.refused.insert(*key)));
            }
        }
        for (producer, uses) in self.namespace {
            if self.refused.contains(&producer) { continue }
            let declaration = declaration_at(producer).expect("indexed ordinary producer");
            let producer_plan = result.bodies.entry(producer).or_default();
            producer_plan.ordinary_result = true;
            producer_plan.ordinary_indexed = self.indexed.remove(&producer);
            for site in uses {
                match site {
                    SnapshotUse::Startup { module, ordinal, storage } => {
                        let source = module_at(module).expect("indexed initializer").source;
                        match result.initializers.entry(source.clone()).or_default().ordinary_calls.entry(ordinal.0) {
                            std::collections::hash_map::Entry::Vacant(site) => {
                                site.insert((declaration.clone(), SourceSpan::new(source.clone(), storage)));
                            }
                            std::collections::hash_map::Entry::Occupied(_) =>
                                return Err("overlapping ordinary aggregate initializer occurrence".to_owned()),
                        }
                    }
                    SnapshotUse::Arm { caller, ordinal, .. } => {
                        install_call(result, caller, ordinal.0, declaration.clone())?;
                    }
                }
            }
        }
        Ok(())
    }
}
struct ModuleInput<'a> {
    source: &'a SourceIdentity,
    items: &'a [ScalarItem],
    structs: &'a [ScalarStruct],
    calls: &'a ModuleCallSites,
}

#[derive(Clone, Copy)]
enum InitializerInput<'a> {
    Owned(&'a ModuleStorageInstall, BodyKey),
    Immediate(OccurrenceOrdinal, BodyKey),
    Plain,
    Unproved,
}

struct InitializerUser<'a> {
    region: &'a ModuleInitializationRegion,
    call: OccurrenceOrdinal,
    target: BodyKey,
    input: InitializerInput<'a>,
}

fn initializer_target(
    declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    target: &ModuleInitializationCallTarget,
) -> Option<BodyKey> {
    let ModuleInitializationCallTarget::Direct { declaration, concrete } = target else {
        return None;
    };
    let &(module, item) = declarations.get(&(&declaration.source, declaration.range))?;
    let arm = match concrete {
        ConcreteCallSelection::Declaration => None,
        ConcreteCallSelection::Overload(selection) => Some(selection.arm_index),
    };
    Some((module, item, arm))
}

enum CheckedBackingIncoming {
    Sink((usize, usize)),
    Wrapper(usize),
}

#[derive(Clone, Copy)]
struct CheckedBackingUse {
    body: BodyKey,
    occurrence: OccurrenceOrdinal,
    closed: bool,
}

fn exact_concrete_body(identity: (usize, usize), concrete: &ConcreteCallSelection) -> (BodyKey, bool) {
    let (arm, exact) = match concrete {
        ConcreteCallSelection::Declaration => (None, true),
        ConcreteCallSelection::Overload(selection) =>
            (Some(selection.arm_index), selection.substitutions.is_empty()),
    };
    ((identity.0, identity.1, arm), exact)
}

#[derive(Default)]
struct CheckedBackingUseCensus {
    excluded: BTreeSet<(usize, usize)>,
    exact_external_uses: BTreeSet<BodyKey>,
    consumers: BTreeMap<BodyKey, Vec<CheckedBackingUse>>,
    opaque: bool,
}

impl ClosedAggregates {
    pub(in crate::scalar) fn install_direct_local_array_moves(
        &mut self, key: BodyKey, cfg: &ScalarReferenceCfg, facts: &crate::scalar::control::CallablePointFacts,
    ) {
        if facts.direct_local_array_moves.is_empty() { return; }
        let plan = self.bodies.entry(key).or_default();
        let rebound: BTreeSet<_> = cfg.points.iter().filter_map(|point| match &point.kind {
            CfgPointKind::Assign { target, .. } if target.projections.is_empty() => Some(&target.binding),
            _ => None,
        }).collect();
        let receipts: HashSet<_> = plan.ordinary_array_descriptor_receivers.values().copied().collect();
        let mut edges = BTreeMap::<_, Vec<_>>::new();
        let mut roots = Vec::new();
        for (&position, (occurrence, source, destination)) in &facts.direct_local_array_moves {
            if rebound.contains(source) || rebound.contains(destination) { continue; }
            edges.entry(source).or_default().push((position, occurrence, destination));
            if cfg.allocations.contains(source) || receipts.contains(&source.declaration_span) {
                roots.push(source);
            }
        }
        while let Some(source) = roots.pop() {
            let Some(transfers) = edges.remove(source) else { continue; };
            if cfg.allocations.contains(source) {
                plan.direct_local_array_roots.insert(source.declaration_span);
            }
            for (position, occurrence, destination) in transfers {
                plan.direct_local_array_moves.insert(position,
                    (occurrence.0, source.declaration_span, destination.declaration_span));
                roots.push(destination);
            }
        }
    }

    pub(in crate::scalar) fn install_direct_array_returns(
        &mut self, project: &ScalarProject, calls: &ProjectCallSiteResults,
        reservations: &AggregateReservations,
        producers: &BTreeMap<BodyKey, DirectArrayDescriptorProducer>,
        exact_receiver: impl Fn(BodyKey, OccurrenceOrdinal, &ScalarType, Option<&ScalarType>) -> Option<(ByteSpan, Option<ByteSpan>)>,
    ) -> Result<(), String> {
        if producers.is_empty() { return Ok(()); }
        let layout = reservations.target_layout.ok_or("direct array ownership requires a target layout")?;
        let module_at = |module: usize| {
            let row = project.modules.get(module)?;
            let sites = calls.modules.get(module)?.as_ref().ok()?;
            Some(ModuleInput { source: &row.source, items: &row.items, structs: &row.structs, calls: sites })
        };
        let declarations = producers.keys().map(|&(module, item, arm)| {
            let input = module_at(module)?;
            let ScalarItem::Function(function) = input.items.get(item)? else { return None };
            if arm.is_some() { return None; }
            Some(((input.source, function.name_span), (module, item)))
        }).collect::<Option<HashMap<_, _>>>().ok_or("missing direct array producer declaration")?;
        let initializers = reservations.modules.iter().map(|&module|
            module_at(module).map(|row| &row.calls.initialization)).collect::<Option<Vec<_>>>()
            .ok_or("direct array call census lacks module initialization")?;
        let census = CheckedBackingUseCensus::collect(reservations, &module_at, &declarations, initializers.into_iter())?;
        for (&producer, proof) in producers {
            if self.bodies.get(&producer).is_some_and(|body|
                body.array_descriptor_return || body.array_descriptor_identity || body.literal_array.is_some())
                || census.opaque || census.excluded.contains(&(producer.0, producer.1))
                || census.exact_external_uses.contains(&producer)
            { continue; }
            let Some(uses) = census.consumers.get(&producer) else { continue; };
            let formal = proof.argument_element();
            let Some(sites) = uses.iter().map(|site| {
                if !site.closed { return None; }
                let (receiver, argument) = exact_receiver(site.body, site.occurrence, proof.element(), formal)?;
                if argument.is_some() != formal.is_some() { return None; }
                Some((site.body, site.occurrence, receiver, argument))
            }).collect::<Option<Vec<_>>>() else { continue; };
            let result_domain = (layout, proof.element().clone());
            let plan = self.bodies.entry(producer).or_default();
            match proof {
                DirectArrayDescriptorProducer::Local(proof) => {
                    if plan.direct_array_return.replace(proof.clone()).is_some() {
                        return Err("duplicate direct array transfer proof".into());
                    }
                    plan.array_descriptor_return = true;
                }
                DirectArrayDescriptorProducer::Formal(_) => plan.array_descriptor_identity = true,
            }
            plan.signed_array_descriptor_result = Some(result_domain.clone());
            for (caller, ordinal, receiver, argument) in sites {
                let plan = self.bodies.entry(caller).or_default();
                if let (Some(argument), Some(element)) = (argument, formal) {
                    if plan.direct_array_descriptor_arguments.insert(ordinal.0, (argument, element.clone())).is_some() {
                        return Err("duplicate direct array argument proof".into());
                    }
                }
                if !plan.array_descriptor_calls.insert(ordinal.0)
                    || plan.ordinary_array_descriptor_receivers.insert(ordinal.0, receiver).is_some()
                    || plan.signed_array_descriptor_calls.insert(ordinal.0, result_domain.clone()).is_some()
                    || plan.signed_ordinary_array_descriptor_receivers.insert(ordinal.0, result_domain.clone()).is_some()
                { return Err("direct array result competes with another call receipt".into()); }
            }
        }
        Ok(())
    }

    pub(in crate::scalar) fn install_projected_record_returns(
        &mut self, project: &ScalarProject, calls: &ProjectCallSiteResults,
        reservations: &AggregateReservations,
        producers: &BTreeMap<BodyKey, crate::scalar::control::ClosedProjectedOwner>,
        close_receiver: impl Fn(BodyKey, &[(OccurrenceOrdinal, &crate::scalar::control::ClosedProjectedOwner)])
            -> Option<crate::scalar::control::ClosedProjectedOwner>,
    ) -> Result<(), String> {
        if producers.is_empty() { return Ok(()); }
        let module_at = |module: usize| {
            let row = project.modules.get(module)?;
            let sites = calls.modules.get(module)?.as_ref().ok()?;
            Some(ModuleInput { source: &row.source, items: &row.items, structs: &row.structs, calls: sites })
        };
        let declarations: HashMap<_, _> = reservations.bodies.iter().filter_map(|(&(module, item, arm), &eligible)| {
            if !eligible || arm.is_some() { return None; }
            let input = module_at(module)?;
            let ScalarItem::Function(function) = input.items.get(item)? else { return None; };
            let ScalarType::Callable { outputs, .. } = &function.signature else { return None; };
            let [output] = outputs.outputs.as_slice() else { return None; };
            matches!(output.ty, ScalarType::Struct(_)).then_some(((input.source, function.name_span), (module, item)))
        }).collect();
        let initializer_regions = reservations.modules.iter().map(|&module|
            module_at(module).map(|row| &row.calls.initialization)).collect::<Option<Vec<_>>>()
            .ok_or("owning record call census lacks module initialization")?;
        let census = CheckedBackingUseCensus::collect(reservations, &module_at, &declarations, initializer_regions.into_iter())?;
        let identities: HashMap<_, _> = declarations.iter().map(|(&(source, span), &(module, item))|
            ((module, item, None), SourceSpan::new(source.clone(), span))).collect();
        let mut proved = producers.clone();
        let mut to_propagate: BTreeSet<_> = proved.keys().copied().collect();
        let mut by_receiver = BTreeMap::<BodyKey, BTreeMap<usize, BodyKey>>::new();
        let mut activated = BTreeSet::new();
        while let Some(producer) = to_propagate.pop_first() {
            let Some(uses) = census.consumers.get(&producer) else { continue; };
            if !identities.contains_key(&producer) || census.opaque || census.excluded.contains(&(producer.0, producer.1))
                || census.exact_external_uses.contains(&producer)
                || uses.iter().any(|site| !site.closed || site.body.2.is_some())
            { return Err("owning record result requires a complete typed call inventory".into()); }
            activated.insert(producer);
            let mut affected = BTreeSet::new();
            for site in uses {
                if by_receiver.entry(site.body).or_default().insert(site.occurrence.0, producer).is_some() {
                    return Err("owning record call has two distinct producers".into());
                }
                if identities.contains_key(&site.body) && !proved.contains_key(&site.body) {
                    affected.insert(site.body);
                }
            }
            for receiver in affected {
                let receipts = by_receiver[&receiver].iter().map(|(&call, producer)| (OccurrenceOrdinal(call), &proved[producer])).collect::<Vec<_>>();
                if let Some(plan) = close_receiver(receiver, &receipts).filter(|plan| plan.returning_record.is_some()) {
                    proved.insert(receiver, plan);
                    to_propagate.insert(receiver);
                }
            }
        }
        let mut closed_receivers = BTreeMap::new();
        for (&receiver, sites) in &by_receiver {
            let receipts = sites.iter().map(|(&call, producer)| (OccurrenceOrdinal(call), &proved[producer])).collect::<Vec<_>>();
            let plan = close_receiver(receiver, &receipts).ok_or("owning record lacks an exact receiver lifecycle")?;
            if let Some(original) = proved.get(&receiver) {
                let before = original.returning_record.as_ref().ok_or("owning record producer lacks its output proof")?;
                let after = plan.returning_record.as_ref().ok_or("owning record relay lost its output proof")?;
                if before.fields != after.fields || before.fields.iter().any(|field| original.elements.get(field) != plan.elements.get(field)) {
                    return Err("owning record relay changed its closed descriptor layout".into());
                }
            } else if plan.returning_record.is_some() {
                return Err("owning record producer was not resolved in its typed call graph".into());
            }
            closed_receivers.insert(receiver, plan);
        }
        for producer in activated {
            let plan = self.bodies.entry(producer).or_default();
            if plan.ordinary_result || plan.returning.is_some() || plan.projected_tree.is_some()
                || plan.projected_record_return.replace(closed_receivers.get(&producer).unwrap_or(&proved[&producer]).clone()).is_some()
            { return Err("owning record producer claims a competing result ABI".into()); }
            plan.ordinary_result = true;
        }
        for (receiver, projected) in closed_receivers {
            let plan = self.bodies.entry(receiver).or_default();
            if plan.projected_tree.is_some() || plan.projected_record_receiver.replace(projected).is_some() {
                return Err("owning record receiver claims a competing lifecycle".into());
            }
            for (ordinal, producer) in by_receiver.remove(&receiver).ok_or("missing owning record receipt sites")? {
                let declaration = identities.get(&producer).ok_or("owning record declaration absent from census")?;
                if plan.ordinary_calls.insert(ordinal, declaration.clone()).is_some() {
                    return Err("owning record call has another ownership route".into());
                }
            }
        }
        Ok(())
    }
}

impl CheckedBackingUseCensus {
    fn collect<'a>(
        reservations: &AggregateReservations,
        module_at: &impl Fn(usize) -> Option<ModuleInput<'a>>,
        declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
        initializers: impl Iterator<Item = &'a ModuleInitializationRegion>,
    ) -> Result<Self, String> {
        let mut census = Self::default();
        let identity = |source, span| declarations.get(&(source, span)).copied();
        for (&body @ (module, item, arm), &monomorphic) in &reservations.bodies {
            let input = module_at(module).ok_or("missing checked backing user module")?;
            let sites = input.calls.function_body(item, arm).ok_or("missing checked backing user body")?;
            census.excluded.extend(sites.callable_escapes.iter().filter_map(|decl| identity(&decl.source, decl.range)));
            for target in sites.allocation_length_call_targets.values() {
                if let ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete } = target {
                    if let Some(target) = identity(source, *declaration_span) {
                        census.exact_external_uses.insert(exact_concrete_body(target, concrete).0);
                    }
                }
            }
            for call in &sites.call_occurrences {
                let Some(site) = sites.sites.get(call.site) else { census.opaque = true; continue; };
                let ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete } = &site.target else { continue };
                let Some(target) = identity(source, *declaration_span) else { continue; };
                let (target, exact) = exact_concrete_body(target, concrete);
                let closed = monomorphic && sites.allocation_length_call_targets.is_empty() && exact;
                census.consumers.entry(target).or_default().push(CheckedBackingUse {
                    body, occurrence: call.ordinal, closed,
                });
            }
        }
        for region in initializers {
            let ModuleInitializationDetail::Occurrences(topology) = &region.detail else {
                census.opaque = true;
                continue;
            };
            census.excluded.extend(topology.callable_escapes.iter().filter_map(|decl| identity(&decl.source, decl.range)));
            for call in &topology.calls {
                match region.call_target(*call) {
                    Some(ModuleInitializationCallTarget::Direct { declaration, concrete }) => {
                        if let Some(target) = identity(&declaration.source, declaration.range) {
                            census.exact_external_uses.insert(exact_concrete_body(target, concrete).0);
                        }
                    }
                    Some(ModuleInitializationCallTarget::Generic { declaration, .. }) => {
                        census.excluded.extend(identity(&declaration.source, declaration.range));
                    }
                    None => census.opaque = true,
                    _ => {}
                }
            }
        }
        Ok(census)
    }
}

#[derive(Default)]
struct IndexedTreeCallableCensus {
    declaration_escapes: BTreeSet<(usize, usize)>,
    exact_external_uses: BTreeSet<BodyKey>,
    consumers: BTreeMap<BodyKey, Vec<CheckedBackingUse>>,
    instantiated_initializers: BTreeMap<BodyKey, Vec<Vec<ScalarType>>>,
}

struct TreeAliasWrite {
    alias: SourceSpan,
    target: SourceSpan,
}

type TreeAliasBodyWrites = BTreeMap<BodyKey, HashMap<OccurrenceOrdinal, TreeAliasWrite>>;

impl IndexedTreeCallableCensus {
    fn collect<'a>(
        reservations: &AggregateReservations,
        module_at: &impl Fn(usize) -> Option<ModuleInput<'a>>,
        declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
        initializers: impl Iterator<Item = &'a ModuleInitializationRegion>,
        module_aliases: Option<&HashMap<SourceSpan, ModuleArrayAliasCandidate>>,
        body_alias_writes: Option<&TreeAliasBodyWrites>,
    ) -> Option<Self> {
        let mut census = Self::default();
        let identity = |source, span| declarations.get(&(source, span)).copied();
        for (&body @ (module, item, arm), &authored) in &reservations.bodies {
            let input = module_at(module)?;
            let sites = input.calls.function_body(item, arm)?;
            if let Some(rows) = body_alias_writes {
                let writes = rows.get(&body);
                census.declaration_escapes.extend(sites.callable_escape_occurrences.iter().filter_map(|(point, decl)| {
                    let allowed = writes.and_then(|writes| writes.get(point)).is_some_and(|alias|
                        module_aliases.is_some_and(|aliases| aliases.contains_key(&alias.alias)));
                    if allowed { None } else { identity(&decl.source, decl.range) }
                }));
            } else {
                census.declaration_escapes.extend(sites.callable_escapes.iter().filter_map(|decl| identity(&decl.source, decl.range)));
            }
            for target in sites.allocation_length_call_targets.values() {
                if let ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete } = target {
                    if let Some(origin) = identity(source, *declaration_span) {
                        census.exact_external_uses.insert(exact_concrete_body(origin, concrete).0);
                    }
                }
            }
            for call in &sites.call_occurrences {
                let site = sites.sites.get(call.site)?;
                let ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete } = &site.target else { continue; };
                let alias = SourceSpan::new(source.clone(), *declaration_span);
                if let Some(family) = module_aliases.and_then(|aliases| aliases.get(&alias)) {
                    if source != input.source || !matches!(concrete, ConcreteCallSelection::Declaration) {
                        return None;
                    }
                    let mut targets = BTreeSet::new();
                    for (target, _) in &family.sources {
                        let (module, item) = identity(&target.source, target.range)?;
                        targets.insert((module, item, None));
                    }
                    for target in targets {
                        census.consumers.entry(target).or_default().push(CheckedBackingUse {
                            body, occurrence: call.ordinal, closed: authored,
                        });
                    }
                    continue;
                }
                let Some(origin) = identity(source, *declaration_span) else { continue; };
                let (target, target_authored) = exact_concrete_body(origin, concrete);
                census.consumers.entry(target).or_default().push(CheckedBackingUse {
                    body, occurrence: call.ordinal, closed: authored && target_authored,
                });
            }
        }
        for region in initializers {
            let ModuleInitializationDetail::Occurrences(topology) = &region.detail else { return None; };
            let escapes: Box<dyn Iterator<Item = &SourceSpan>> = match module_aliases {
                Some(aliases) => Box::new(module_callable_initializer_escapes(topology, &region.source, aliases)),
                None => Box::new(topology.callable_escapes.iter()),
            };
            census.declaration_escapes.extend(escapes.filter_map(|decl| identity(&decl.source, decl.range)));
            for call in &topology.calls {
                match region.call_target(*call)? {
                    ModuleInitializationCallTarget::Direct { declaration, concrete } => {
                        if let Some(origin) = identity(&declaration.source, declaration.range) {
                            census.exact_external_uses.insert(exact_concrete_body(origin, concrete).0);
                        }
                    }
                    ModuleInitializationCallTarget::Generic { declaration, type_arguments } => {
                        if let Some((module, item)) = identity(&declaration.source, declaration.range) {
                            census.instantiated_initializers.entry((module, item, None)).or_default().push(type_arguments.clone());
                        }
                    }
                    _ => {}
                }
            }
        }
        Some(census)
    }
}

fn closed_checked_backing_consumers(
    census: &CheckedBackingUseCensus,
    bodies: &BTreeMap<BodyKey, Body<'_>>,
    declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    producer: BodyKey,
) -> Option<Vec<(BodyKey, CheckedBackingIncoming)>> {
    let identity = (producer.0, producer.1);
    if census.opaque || census.excluded.contains(&identity) || census.exact_external_uses.contains(&producer) {
        return None;
    }
    let sites = census.consumers.get(&producer)?;
    let mut receivers = Vec::with_capacity(sites.len());
    for &CheckedBackingUse { body: key, occurrence, closed } in sites {
        if !closed || key == producer { return None; }
        let body = bodies.get(&key)?;
        let facts = body.facts?;
        let incoming = if let Some((destination, callee, point)) = facts.checked_backing_assignment {
            if callee != occurrence.0 || target_body(declarations, body.cfg, point) != Some(producer) {
                return None;
            }
            if body.sites.call_occurrences.len() != 1 {
                let passive = facts.passive_descriptor_read.as_ref()?;
                let reader = target_body(declarations, body.cfg, passive.call)?;
                if !bodies.get(&reader).and_then(|body| body.facts)
                    .and_then(|facts| facts.read_formal_fields.get(&0))
                    .is_some_and(|field| field == &passive.field)
                    || prove_read_views((reader, ReadSource::Carrier(0)), bodies, declarations, &mut BTreeSet::new()).is_err()
                { return None; }
            }
            CheckedBackingIncoming::Sink((destination, callee))
        } else if let Some((callee, point)) = facts.checked_backing_forward {
            if body.sites.call_occurrences.len() != 1 || callee != occurrence
                || target_body(declarations, body.cfg, point) != Some(producer)
            { return None; }
            CheckedBackingIncoming::Wrapper(callee.0)
        } else { return None; };
        receivers.push((key, incoming));
    }
    Some(receivers)
}

// A source-private wrapper may pass through the exact checked referent
// and the matching hidden backing together. Test the authored output and
// its CFG origin; a call to the right declaration is not sufficient.
fn closed_checked_projected_forward(
    caller: &Body<'_>, occurrence: OccurrenceOrdinal, producer: BodyKey,
    declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    mode: ScalarReferenceMutability, project: Option<&ScalarProject>,
) -> Option<()> {
    if !caller.sites.boundary.parameters.iter().all(|formal| project.map_or_else(|| ordinary_value(&formal.ty), |project| passive_checked_relay_argument(project, &formal.ty)))
        || !matches!(caller.sites.boundary.root_outputs.as_slice(), [RootOutputType {
            output: 0, ty: ScalarType::CheckedReference { mutability, inner },
        }] if *mutability == mode && ordinary_value(inner))
        || !caller.sites.declared_unsafe_calls.is_empty()
        || !caller.sites.structure.module_storage_uses.is_empty()
    { return None; }
    let root = caller.sites.structure.blocks.get(caller.sites.structure.root.0)?;
    let [item] = root.items.as_slice() else {
        let call = caller.cfg.primary_call_point(occurrence)?;
        if target_body(declarations, caller.cfg, call)? != producer { return None; }
        let (_, optional) = checked_projected_call_origins(caller, call, mode)?;
        return lexical_checked_forward_terminal(caller, occurrence, call, mode, optional, project);
    };
    if !matches!(&item.kind, BlockItemKind::FinalOutput(slot) if slot.output == 0 && slot.expression == occurrence) {
        return None;
    }
    let call = caller.cfg.primary_call_point(occurrence)?;
    if target_body(declarations, caller.cfg, call)? != producer { return None; }
    let at = caller.cfg.points.get(call.0)?;
    let [next] = at.successors.as_slice() else { return None; };
    let terminal = caller.cfg.points.get(next.0)?;
    if !matches!(terminal.kind, CfgPointKind::ReturnOutput {
        output: 0, value_point, checked: true,
    } if value_point == call) { return None; }
    let origins = at.possible_origins.as_ref()?;
    if terminal.possible_origins.as_ref() != Some(origins) || origins.is_empty() { return None; }
    let mut fresh = false;
    for id in origins {
        match caller.cfg.facts.get(id.0)? {
            ReferenceOrigin::Null { .. } => {},
            ReferenceOrigin::Fresh { loan, .. } if loan.mode == mode && matches!(loan.origin_place.binding.kind,
                ReferenceBindingKind::CallOutput { point, output: 0 } if point == call) => fresh = true,
            _ => return None,
        }
    }
    fresh.then_some(())
}

fn exact_conditional_checked_relay_leaves(
    caller: &Body<'_>, mode: ScalarReferenceMutability,
    query: impl FnOnce(OccurrenceOrdinal, &BTreeMap<CfgPointId, usize>) -> Option<BTreeSet<usize>>,
) -> Option<BTreeSet<usize>> {
    if !wholly_checked_receiver_body(caller) || !caller.sites.structure.module_storage_uses.is_empty()
        || !caller.sites.boundary.parameters.iter().all(|formal| ordinary_value(&formal.ty))
        || !matches!(caller.sites.boundary.root_outputs.as_slice(), [RootOutputType {
            output: 0, ty: ScalarType::CheckedReference { inner, mutability },
        }] if *mutability == mode && ordinary_value(inner))
    { return None; }
    let root = caller.sites.structure.blocks.get(caller.sites.structure.root.0)?;
    let [item] = root.items.as_slice() else { return None; };
    let BlockItemKind::FinalOutput(slot) = &item.kind else { return None; };
    if slot.output != 0 { return None; }
    let allowed = caller.sites.call_occurrences.iter().filter_map(|entry| {
        let point = caller.cfg.primary_call_point(entry.ordinal)?;
        matches!(&caller.cfg.points.get(point.0)?.kind,
            CfgPointKind::Call { target: ResolvedCallTarget::ModuleCallable { .. }, output: 0, .. })
            .then_some((point, entry.ordinal.0))
    }).collect();
    query(slot.expression, &allowed)
}

// This is only a typing nomination. Named producers cannot change
// their private ABI until the complete typed consumer census is closed.
pub(in crate::scalar) fn private_mutable_projected_return_candidate(function: &ScalarFunction) -> bool {
    if function.body.unsafe_context || !function.overload_arms.is_empty()
        || !(function.name.is_empty() || crate::scalar::typecheck::is_module_private_name(&function.name))
    { return false; }
    // A declared type parameter may nominate the authored occurrence;
    // the uninstantiated recipe cannot authorize any physical layout.
    let nominal_scalar = |ty: &ScalarType| ordinary_value(ty) || matches!(ty,
        ScalarType::Named { name, .. } if function.generic_parameters.iter().any(|formal| formal.name == *name));
    matches!(&function.signature, ScalarType::Callable { parameters, outputs }
        if parameters.iter().all(|parameter| nominal_scalar(parameter) || matches!(parameter,
            ScalarType::RuntimeArray { element, .. }
                if matches!(element.as_ref(), ScalarType::Struct(_) | ScalarType::Named { .. })))
            && matches!(outputs.outputs.as_slice(), [output]
            if matches!(&output.ty, ScalarType::CheckedReference { mutability: ScalarReferenceMutability::Mutable, inner }
                if nominal_scalar(inner))))
}

pub(in crate::scalar) type CheckedProjectedReceiver = ((usize, usize), bool);

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::scalar) enum ProjectedCheckedUse {
    Binding(CheckedProjectedReceiver),
    Discard(bool),
    ImmediateRead(usize, bool),
}
impl ProjectedCheckedUse {
    pub(in crate::scalar) fn optional(self) -> bool {
        match self {
            Self::Binding((_, optional)) | Self::Discard(optional) | Self::ImmediateRead(_, optional) => optional,
        }
    }
    pub(in crate::scalar) fn with_optional(self, optional: bool) -> Self {
        match self {
            Self::Binding((binding, _)) => Self::Binding((binding, optional)),
            Self::Discard(_) => Self::Discard(optional),
            Self::ImmediateRead(place, _) => Self::ImmediateRead(place, optional),
        }
    }

}

pub(in crate::scalar) type CheckedGenericReceiver =
    (BodyKey, usize, ProjectedCheckedUse, usize, ScalarReferenceMutability);
type ConcreteCheckedRecipe = (BodyKey, usize);
type ConcreteCheckedVariants = std::sync::Arc<[ConcreteCheckedRecipe]>;
pub(in crate::scalar) struct CheckedProjectedGenericCohort {
    pub(in crate::scalar) recipes: BTreeMap<BodyKey, Vec<Vec<ScalarType>>>,
    pub(in crate::scalar) ordinary_producers: BTreeMap<BodyKey, crate::scalar::control::ClosedProjectedOwner>,
    pub(in crate::scalar) receivers: Vec<(BodyKey, usize, ProjectedCheckedUse, usize, ConcreteCheckedVariants, ScalarReferenceMutability)>,
    pub(in crate::scalar) relays: BTreeMap<BodyKey, BTreeSet<usize>>,
}


fn checked_projected_receiver_uses(
    caller: &Body<'_>, occurrence: OccurrenceOrdinal,
    producer: BodyKey, declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    mode: ScalarReferenceMutability,
) -> Option<(((usize, usize), bool), BTreeSet<CfgPointId>)> {
    let call = caller.cfg.primary_call_point(occurrence)?;
    if target_body(declarations, caller.cfg, call)? != producer { return None; }
    exact_checked_projected_receiver_uses(caller, occurrence, call, None, None, false, mode)
}

// Store the exact caller action once. Moving/copying its checked scalar
// never substitutes a different physical allocation or a later exit.
fn install_closed_projected_use(
    body: &mut ClosedBody, ordinal: usize, used: ProjectedCheckedUse, root: usize, mode: ScalarReferenceMutability,
) {
    match used {
        ProjectedCheckedUse::Binding(receipt) => {
            body.projected_checked_receivers.insert(ordinal, receipt);
            if receipt.0.0 != root {
                body.projected_checked_exits.entry(receipt.0.0).or_default().insert(receipt.0.1, ordinal);
            }
            if mode == ScalarReferenceMutability::Mutable { body.projected_checked_mutable_receivers.insert(ordinal); }
        }
        ProjectedCheckedUse::Discard(optional) => { body.projected_checked_discards.insert(ordinal, optional); }
        ProjectedCheckedUse::ImmediateRead(place, optional) => {
            body.projected_checked_immediate_reads.insert(ordinal, (place, optional));
        }
    }
}

fn same_projected_checked_use(
    body: &ClosedBody, ordinal: usize, used: ProjectedCheckedUse, root: usize, mode: ScalarReferenceMutability,
) -> bool {
    match used {
        ProjectedCheckedUse::Binding(receipt) => body.projected_checked_receivers.get(&ordinal) == Some(&receipt)
            && body.projected_checked_mutable_receivers.contains(&ordinal) == (mode == ScalarReferenceMutability::Mutable)
            && (receipt.0.0 == root || body.projected_checked_exits.get(&receipt.0.0)
                .and_then(|exits| exits.get(&receipt.0.1)) == Some(&ordinal)),
        ProjectedCheckedUse::Discard(optional) => body.projected_checked_discards.get(&ordinal) == Some(&optional),
        ProjectedCheckedUse::ImmediateRead(place, optional) => body.projected_checked_immediate_reads.get(&ordinal) == Some(&(place, optional)),
    }
}

fn classify_closed_projected_use<'a>(
    caller: &Body<'a>, occurrence: OccurrenceOrdinal, call: CfgPointId,
    index: Option<&CheckedReceiverUseIndex>,
    aliases: &std::cell::OnceCell<CheckedReceiverAliasRows<'a>>,
    mode: ScalarReferenceMutability,
) -> Option<ProjectedCheckedUse> {
    classify_closed_projected_use_with_caller_loans(caller, occurrence, call, index, aliases, mode, &BTreeSet::new())
}

fn classify_closed_projected_use_with_caller_loans<'a>(
    caller: &Body<'a>, occurrence: OccurrenceOrdinal, call: CfgPointId,
    index: Option<&CheckedReceiverUseIndex>,
    aliases: &std::cell::OnceCell<CheckedReceiverAliasRows<'a>>,
    mode: ScalarReferenceMutability, borrowed: &BTreeSet<usize>,
) -> Option<ProjectedCheckedUse> {
    exact_checked_projected_receiver_uses_with_caller_loans(caller, occurrence, call, index, Some(aliases), true, mode, borrowed)
        .map(|(position, _)| ProjectedCheckedUse::Binding(position))
        .or_else(|| checked_projected_result_discard_with_caller_loans(caller, occurrence, call, index, mode, borrowed)
            .map(ProjectedCheckedUse::Discard))
        .or_else(|| {
            if !borrowed.is_empty() { return None; }
            checked_projected_immediate_read(caller, occurrence, call, index, mode)
                .map(|(place, optional)| ProjectedCheckedUse::ImmediateRead(place, optional))
        })
}

fn selected_receiver_index(caller: &Body<'_>) -> Option<CheckedReceiverUseIndex> {
    CheckedReceiverUseIndex::build(caller, caller.sites.call_occurrences.iter()
        .map(|entry| entry.ordinal).filter(|&ordinal| caller.cfg.primary_call_point(ordinal)
            .and_then(|call| caller.cfg.points.get(call.0))
            .is_some_and(|point| point.possible_origins.is_some())))
}

struct CheckedReceiverUseIndex {
    receiver_positions: HashMap<OccurrenceOrdinal, Option<(usize, ByteSpan, usize, ScalarReferenceMutability)>>,
    origin_uses: HashMap<ReferenceOriginId, Vec<CfgPointId>>,
    exact_exits: HashMap<(usize, ByteSpan), bool>,
    discarded: HashSet<OccurrenceOrdinal>,
    immediate_places: HashMap<OccurrenceOrdinal, Option<OccurrenceOrdinal>>,
    shared_descendants: HashMap<CfgPointId, Vec<ReferenceOriginId>>,
}

fn exact_checked_receiver_item(item: &crate::scalar::control::BlockItem)
    -> Option<(OccurrenceOrdinal, ByteSpan, usize, ScalarReferenceMutability)>
{
    let BlockItemKind::Binding(candidate) = &item.kind else { return None; };
    let BindingInitialization::Outputs(outputs) = &candidate.initialization else { return None; };
    let [receiver] = candidate.receivers() else { return None; };
    let ScalarType::CheckedReference { mutability, inner } = &receiver.ty else { return None; };
    if !ordinary_value(inner) || !outputs.secondary.is_empty() { return None; }
    Some((outputs.primary, receiver.span, item.position, *mutability))
}

fn wholly_checked_receiver_body(caller: &Body<'_>) -> bool {
    caller.sites.declared_unsafe_calls.is_empty() &&
        !caller.cfg.points.iter().any(|point| matches!(&point.kind,
            CfgPointKind::Evaluate(ScalarExpression::RawAddress { .. })))
}

impl CheckedReceiverUseIndex {
    fn build(caller: &Body<'_>, calls: impl Iterator<Item = OccurrenceOrdinal>) -> Option<Self> {
        if !caller.sites.declared_unsafe_calls.is_empty() { return None; }
        let selected: HashSet<_> = calls.collect();
        let mut receiver_positions = HashMap::new();
        let mut discarded = HashSet::new();
        for (block, region) in caller.sites.structure.blocks.iter().enumerate() {
            for item in &region.items {
                if let Some((occurrence, span, index, mode)) = exact_checked_receiver_item(item) {
                    if selected.contains(&occurrence) {
                        receiver_positions.entry(occurrence).and_modify(|found| *found = None).or_insert(Some((block, span, index, mode)));
                    }
                } else if let BlockItemKind::Evaluation { expression } = item.kind {
                    if selected.contains(&expression) && !discarded.insert(expression) { return None; }
                }
            }
        }
        let mut origin_uses = HashMap::new();
        let mut shared_descendants = HashMap::new();
        for &occurrence in &selected {
            let point = caller.cfg.primary_call_point(occurrence)?;
            for &origin in caller.cfg.points.get(point.0)?.possible_origins.as_ref()? {
                if matches!(caller.cfg.facts.get(origin.0), Some(ReferenceOrigin::Fresh { loan, .. }) if loan.mode == ScalarReferenceMutability::Mutable) {
                    shared_descendants.entry(point).or_insert_with(Vec::new);
                }
                origin_uses.entry(origin).or_insert_with(Vec::new);
            }
        }
        if !shared_descendants.is_empty() {
            for (offset, origin) in caller.cfg.facts.iter().enumerate() {
                if let Some((call, _, _)) = projected_shared_child_parent(origin) {
                    if let Some(descendants) = shared_descendants.get_mut(&call) {
                        let child = ReferenceOriginId(offset);
                        descendants.push(child);
                        origin_uses.entry(child).or_insert_with(Vec::new);
                    }
                }
            }
        }
        let mut exact_exits = HashMap::new();
        for point in &caller.cfg.points {
            if matches!(&point.kind, CfgPointKind::Evaluate(ScalarExpression::RawAddress { .. })) { return None; }
            if matches!(point.kind, CfgPointKind::ScopeExit) {
                exact_exits.entry((point.scope.0, point.source_span.range)).and_modify(|unique| *unique = false).or_insert(true);
            }
            for origin in point.possible_origins.iter().flatten() {
                if let Some(points) = origin_uses.get_mut(origin) {
                    points.push(point.id);
                }
            }
        }
        let mut immediate_places = HashMap::new();
        for (operand, place) in checked_read_operands(caller) {
            if selected.contains(&operand) {
                immediate_places.entry(operand).and_modify(|found| *found = None).or_insert(Some(place));
            }
        }
        Some(Self { receiver_positions, origin_uses, exact_exits, discarded, immediate_places, shared_descendants })
    }
}

fn projected_shared_child_parent(fact: &ReferenceOrigin) -> Option<(CfgPointId, &ReturnedAllocationId, &ReferenceLoanId)> {
    let ReferenceOrigin::Fresh { allocation, loan } = fact else { return None; };
    if loan.mode != ScalarReferenceMutability::Shared { return None; }
    let parent = loan.parent.as_deref()?;
    if parent.parent.is_some() || parent.mode != ScalarReferenceMutability::Mutable
        || loan.origin_place.binding != parent.origin_place.binding { return None; }
    let ReferenceBindingKind::CallOutput { point, output: 0 } = parent.origin_place.binding.kind else { return None; };
    Some((point, allocation, parent))
}

fn exact_checked_projected_receiver_uses<'a>(
    caller: &Body<'a>, occurrence: OccurrenceOrdinal, call: CfgPointId, uses: Option<&CheckedReceiverUseIndex>,
    aliases: Option<&std::cell::OnceCell<CheckedReceiverAliasRows<'a>>>,
    allow_nested: bool, mode: ScalarReferenceMutability,
) -> Option<(((usize, usize), bool), BTreeSet<CfgPointId>)> {
    exact_checked_projected_receiver_uses_with_caller_loans(caller, occurrence, call, uses, aliases, allow_nested, mode, &BTreeSet::new())
}

fn exact_checked_projected_receiver_uses_with_caller_loans<'a>(
    caller: &Body<'a>, occurrence: OccurrenceOrdinal, call: CfgPointId, uses: Option<&CheckedReceiverUseIndex>,
    aliases: Option<&std::cell::OnceCell<CheckedReceiverAliasRows<'a>>>,
    allow_nested: bool, mode: ScalarReferenceMutability, borrowed: &BTreeSet<usize>,
) -> Option<(((usize, usize), bool), BTreeSet<CfgPointId>)> {
    let at = caller.cfg.points.get(call.0)?;
    let [bind] = at.successors.as_slice() else { return None; };
    let bound = caller.cfg.points.get(bind.0)?;
    let CfgPointKind::Bind { binding } = &bound.kind else { return None; };
    // Raw escapes are not represented by the checked-origin census.
    if uses.is_none() && !wholly_checked_receiver_body(caller) { return None; }
    let root = caller.sites.structure.root.0;
    let (block, item) = if let Some(uses) = uses {
        let (block, span, item, found_mode) = uses.receiver_positions.get(&occurrence)?.as_ref()?;
        let region = caller.sites.structure.blocks.get(*block)?;
        (*span == binding.declaration_span && region.span == binding.block_span && *found_mode == mode).then_some((*block, *item))?
    } else {
        let block = if caller.sites.structure.blocks.get(root)?.span == binding.block_span {
            root
        } else if allow_nested {
            let mut known = caller.sites.structure.blocks.iter().enumerate().filter(|(_, block)| block.span == binding.block_span);
            let (block, _) = known.next()?;
            if known.next().is_some() { return None; }
            block
        } else { return None; };
        let mut receivers = caller.sites.structure.blocks.get(block)?.items.iter()
            .filter_map(exact_checked_receiver_item).filter_map(|(found, span, position, found_mode)|
                (found == occurrence && span == binding.declaration_span && found_mode == mode).then_some(position));
        let item = receivers.next()?;
        if receivers.next().is_some() { return None; }
        (block, item)
    };
    let enclosing = if block == root { None } else {
        if !allow_nested || at.scope != bound.scope { return None; }
        let span = caller.sites.structure.blocks.get(block)?.span;
        if let Some(uses) = uses {
            if uses.exact_exits.get(&(bound.scope.0, span)) != Some(&true) { return None; }
        } else {
            let mut exits = caller.cfg.points.iter().filter(|point| matches!(point.kind, CfgPointKind::ScopeExit)
                && point.scope == bound.scope && point.source_span.range == span);
            exits.next()?;
            if exits.next().is_some() { return None; }
        }
        Some(span)
    };
    let (originals, mut optional) = checked_projected_call_origins_with_caller_loans(caller, call, mode, borrowed)?;
    optional |= !borrowed.is_empty();
    if bound.possible_origins.as_ref() != Some(originals) { return None; }
    let owned_descendants = if mode != ScalarReferenceMutability::Mutable {
        std::borrow::Cow::Borrowed(&[][..])
    } else if let Some(index) = uses {
        std::borrow::Cow::Borrowed(index.shared_descendants.get(&call)?.as_slice())
    } else {
        std::borrow::Cow::Owned(caller.cfg.facts.iter().enumerate().filter_map(|(offset, fact)|
            projected_shared_child_parent(fact).filter(|(owner, _, _)| *owner == call).map(|_| ReferenceOriginId(offset))).collect())
    };
    let mut joined = None;
    if !owned_descendants.is_empty() {
        let mut parent_by_allocation = HashMap::<_, Vec<_>>::new();
        for id in originals {
            if let ReferenceOrigin::Fresh { allocation, loan } = caller.cfg.facts.get(id.0)? {
                parent_by_allocation.entry(allocation).or_default().push(loan);
            }
        }
        for &candidate in owned_descendants.iter() {
            let (_, allocation, parent) = projected_shared_child_parent(caller.cfg.facts.get(candidate.0)?)?;
            if !parent_by_allocation.get(allocation).is_some_and(|loans| loans.contains(&parent)) { return None; }
            joined.get_or_insert_with(|| originals.clone()).insert(candidate);
        }
    }
    let origins = joined.as_ref().unwrap_or(originals);
    let search = projected_origin_uses(caller, call, origins, borrowed);
    let observed = if let Some(index) = uses {
        let mut points = Vec::<CfgPointId>::new();
        for origin in search.iter() {
            points.extend(index.origin_uses.get(origin)?);
        }
        points.sort_unstable();
        points.dedup();
        validate_checked_receiver_uses(caller, points.into_iter().map(|id| &caller.cfg.points[id.0]), origins, originals, binding, call, *bind, enclosing, aliases, mode, None)?
    } else {
        validate_checked_receiver_uses(caller, caller.cfg.points.iter()
            .filter(|point| borrowed.is_empty()
                || point.possible_origins.as_ref().is_some_and(|possible| !possible.is_disjoint(&search))), origins, originals, binding, call, *bind, enclosing, aliases, mode, None)?
    };
    Some((((block, item), optional), observed))
}

// Caller loan alternatives may already be live as arguments before
// the invocation. Only fresh results of this exact call participate in
// analysis of its physical original's cleanup, not those prior loans.
fn projected_origin_uses<'a>(
    caller: &Body<'_>, call: CfgPointId, origins: &'a BTreeSet<ReferenceOriginId>, borrowed: &BTreeSet<usize>,
) -> std::borrow::Cow<'a, BTreeSet<ReferenceOriginId>> {
    if borrowed.is_empty() { return std::borrow::Cow::Borrowed(origins); }
    std::borrow::Cow::Owned(origins.iter().copied().filter(|origin|
        matches!(caller.cfg.facts.get(origin.0), Some(ReferenceOrigin::Fresh { loan, .. })
            if matches!(loan.origin_place.binding.kind, ReferenceBindingKind::CallOutput { point, output: 0 } if point == call)))
        .collect())
}

fn checked_projected_call_origins<'a>(
    caller: &'a Body<'_>, call: CfgPointId, mode: ScalarReferenceMutability,
) -> Option<(&'a BTreeSet<ReferenceOriginId>, bool)> {
    checked_projected_call_origins_with_caller_loans(caller, call, mode, &BTreeSet::new())
}

fn checked_projected_call_origins_with_caller_loans<'a>(
    caller: &'a Body<'_>, call: CfgPointId, mode: ScalarReferenceMutability,
    borrowed: &BTreeSet<usize>,
) -> Option<(&'a BTreeSet<ReferenceOriginId>, bool)> {
    let actual = caller.cfg.points.get(call.0)?;
    let CfgPointKind::Call { argument_points, .. } = &actual.kind else { return None; };
    let mut from_arguments = BTreeSet::new();
    for &parameter in borrowed {
        let point = *argument_points.get(parameter)?;
        from_arguments.extend(caller.cfg.points.get(point.0)?.possible_origins.as_ref()?.iter().copied());
    }
    let origins = caller.cfg.points.get(call.0)?.possible_origins.as_ref()?;
    // Every alternative is a fresh result of this exact call, output and
    // loan mode, or an authored null. Opaque and empty sets cannot own a base.
    let mut optional = false;
    let mut fresh = false;
    for &origin in origins {
        match caller.cfg.facts.get(origin.0)? {
            ReferenceOrigin::Null { .. } => optional = true,
            ReferenceOrigin::Fresh { loan, .. } if loan.mode == mode
                && matches!(loan.origin_place.binding.kind, ReferenceBindingKind::CallOutput { point, output: 0 }
                    if point == call) => fresh = true,
            ReferenceOrigin::Fresh { loan, .. } | ReferenceOrigin::BorrowedFrom { loan, .. }
                if loan.mode == mode && from_arguments.contains(&origin) => {},
            _ => return None,
        }
    }
    if !fresh { return None; }
    Some((origins, optional))
}

struct MixedNamedForward {
    calls: BTreeMap<usize, BodyKey>,
    absent: BTreeSet<usize>,
}

fn exact_mixed_named_forward_edges(
    caller: &Body<'_>, body: BodyKey, project: &ScalarProject,
    references: &ProjectReferenceResults,
    declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    mode: ScalarReferenceMutability,
) -> Option<MixedNamedForward> {
    let sites = caller.sites;
    if !wholly_checked_receiver_body(caller) || !sites.structure.module_storage_uses.is_empty()
        || !sites.boundary.parameters.iter().all(|formal| passive_checked_relay_argument(project, &formal.ty))
        || !matches!(sites.boundary.root_outputs.as_slice(),
            [RootOutputType { output: 0, ty: ScalarType::CheckedReference { mutability, inner } }]
                if *mutability == mode && ordinary_value(inner))
    { return None; }
    let root = sites.structure.blocks.get(sites.structure.root.0)?;
    let mut outputs = root.final_outputs();
    let returned = outputs.next().filter(|slot| slot.output == 0)?;
    if outputs.next().is_some() { return None; }
    let exact = references.projected_array_extents(body.0, body.1, body.2)?;
    let allowed = sites.call_occurrences.iter().filter_map(|site| {
        let point = caller.cfg.primary_call_point(site.ordinal)?;
        target_body(declarations, caller.cfg, point).map(|_| (point, site.ordinal.0))
    }).collect();
    let (leaves, absent, _) = exact.checked_forward_leaves_with_absence(returned.expression, &allowed, mode, true)?;
    let calls = leaves.into_iter().map(|ordinal| {
        let point = caller.cfg.primary_call_point(OccurrenceOrdinal(ordinal))?;
        Some((ordinal, target_body(declarations, caller.cfg, point)?))
    }).collect::<Option<_>>()?;
    Some(MixedNamedForward { calls, absent })
}

fn exact_inline_conditional_return_leaves(
    caller: &Body<'_>, body: BodyKey, uses: &crate::scalar::anonymous_callable::InlineCheckedBody,
    project: &ScalarProject,
    references: &ProjectReferenceResults,
    declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    mode: ScalarReferenceMutability,
) -> Option<(BTreeSet<usize>, BTreeSet<usize>, BTreeSet<usize>)> {
    let sites = caller.sites;
    if !wholly_checked_receiver_body(caller) || !sites.structure.module_storage_uses.is_empty()
        || !sites.boundary.parameters.iter().all(|formal| passive_checked_relay_argument(project, &formal.ty)
            || matches!(&formal.ty, ScalarType::CheckedReference { mutability, inner }
                if *mutability == mode && ordinary_value(inner)))
        || !matches!(sites.boundary.root_outputs.as_slice(),
            [RootOutputType { output: 0, ty: ScalarType::CheckedReference { mutability, inner } }]
                if *mutability == mode && ordinary_value(inner))
    { return None; }
    let root = sites.structure.blocks.get(sites.structure.root.0)?;
    let mut outputs = root.final_outputs();
    let returned = outputs.next().filter(|slot| slot.output == 0)?;
    if outputs.next().is_some() { return None; }
    let exact = references.projected_array_extents(body.0, body.1, body.2)?;
    let mut allowed = uses.calls.keys().copied().map(|ordinal| {
        let point = caller.cfg.primary_call_point(OccurrenceOrdinal(ordinal))?;
        matches!(&caller.cfg.points.get(point.0)?.kind,
            CfgPointKind::Call { target: ResolvedCallTarget::LocalCallable(_), output: 0, .. })
            .then_some((point, ordinal))
    }).collect::<Option<BTreeMap<_, _>>>()?;
    for call in &sites.call_occurrences {
        let Some(point) = caller.cfg.primary_call_point(call.ordinal) else { continue; };
        if target_body(declarations, caller.cfg, point).is_some() {
            allowed.insert(point, call.ordinal.0);
        }
    }
    exact.checked_forward_leaves_with_caller_loans(returned.expression, &allowed, mode, true, &sites.boundary.parameters)
        .map(|(leaves, absent, _, borrowed)| (leaves, absent, borrowed))
}

fn lexical_checked_forward_terminal(
    caller: &Body<'_>, occurrence: OccurrenceOrdinal, call: CfgPointId,
    mode: ScalarReferenceMutability, optional: bool, project: Option<&ScalarProject>,
) -> Option<()> {
    lexical_checked_forward_terminal_with_caller_loans(caller, occurrence, call, mode, optional, project, &BTreeSet::new())
}

fn exact_caller_loan_forward(
    caller: &Body<'_>, occurrence: OccurrenceOrdinal, call: CfgPointId,
    mode: ScalarReferenceMutability, project: &ScalarProject, borrowed: &BTreeSet<usize>,
    references: &ProjectReferenceResults, body: BodyKey,
) -> Option<(BTreeSet<usize>, BTreeSet<usize>)> {
    let (origins, optional) = checked_projected_call_origins_with_caller_loans(caller, call, mode, borrowed)?;
    let absent = if lexical_checked_forward_terminal_with_caller_loans(caller, occurrence, call, mode, optional, Some(project), borrowed).is_some() {
        BTreeSet::new()
    } else {
        if !wholly_checked_receiver_body(caller) || !caller.sites.structure.module_storage_uses.is_empty() { return None; }
        let root = caller.sites.structure.blocks.get(caller.sites.structure.root.0)?;
        let mut slots = root.final_outputs();
        let result = slots.next().filter(|slot| slot.output == 0)?;
        if slots.next().is_some() { return None; }
        references.projected_array_extents(body.0, body.1, body.2)?
            .nullable_caller_loan_relay(result.expression, call, mode)?
    };
    let mut forwards = BTreeSet::new();
    for &origin in origins {
        match caller.cfg.facts.get(origin.0)? {
            ReferenceOrigin::Null { .. } => {},
            ReferenceOrigin::Fresh { loan, .. } if matches!(loan.origin_place.binding.kind,
                ReferenceBindingKind::CallOutput { point, output: 0 } if point == call) => {},
            ReferenceOrigin::BorrowedFrom { parameter, loan } => {
                let formal = caller.sites.boundary.parameters.get(*parameter)?;
                if formal.ordinal != *parameter || formal.span != loan.origin_place.binding.declaration_span
                    || &loan.origin_place.binding.source != caller.source || loan.mode != mode || loan.parent.is_some() || !loan.origin_place.projections.is_empty()
                { return None; }
                forwards.insert(*parameter);
            }
            _ => return None,
        }
    }
    (!forwards.is_empty()).then_some((forwards, absent))
}

fn lexical_checked_forward_terminal_with_caller_loans(
    caller: &Body<'_>, occurrence: OccurrenceOrdinal, call: CfgPointId,
    mode: ScalarReferenceMutability, optional: bool, project: Option<&ScalarProject>, borrowed: &BTreeSet<usize>,
) -> Option<()> {
    if !wholly_checked_receiver_body(caller)
        || !caller.sites.boundary.parameters.iter().all(|formal| project.map_or_else(|| ordinary_value(&formal.ty), |project| passive_checked_relay_argument(project, &formal.ty))
            || !borrowed.is_empty() && matches!(&formal.ty, ScalarType::CheckedReference { mutability, inner }
                if *mutability == mode && ordinary_value(inner)))
        || !matches!(caller.sites.boundary.root_outputs.as_slice(), [RootOutputType {
            output: 0, ty: ScalarType::CheckedReference { inner, mutability },
        }] if *mutability == mode && ordinary_value(inner))
    { return None; }
    let root = caller.sites.structure.blocks.get(caller.sites.structure.root.0)?;
    let mut slots = root.final_outputs();
    let slot = slots.next()?;
    if slot.output != 0 || slots.next().is_some() { return None; }
    let (origins, may_be_null) = checked_projected_call_origins_with_caller_loans(caller, call, mode, borrowed)?;
    if may_be_null != optional { return None; }
    let at = caller.cfg.points.get(call.0)?;
    let successor = |point: &ReferenceFlowPoint| {
        let [next] = point.successors.as_slice() else { return None; };
        (next.0 > point.id.0).then(|| caller.cfg.points.get(next.0)).flatten()
    };
    let terminal = |point: &ReferenceFlowPoint, value| {
        (point.possible_origins.as_ref() == Some(origins)
            && matches!(point.kind, CfgPointKind::ReturnOutput { output: 0, value_point, checked: true } if value_point == value))
            .then_some(())
    };
    let next = successor(at)?;
    if slot.expression == occurrence { return terminal(next, call); }

    let CfgPointKind::Bind { binding: initial } = &next.kind else { return None; };
    if initial.block_span != root.span || initial.kind != ReferenceBindingKind::Declared || next.scope != at.scope {
        return None;
    }
    let mut declarations = root.items.iter().filter_map(exact_checked_receiver_item).filter(|&(value, span, _, ty)|
        value == occurrence && span == initial.declaration_span && ty == mode);
    declarations.next()?;
    if declarations.next().is_some() { return None; }

    if mode == ScalarReferenceMutability::Mutable {
        let points = &caller.cfg.points;
        if let [.., output, exit, end] = points.as_slice() {
            if let CfgPointKind::ReturnOutput { output: 0, value_point, checked: true } = output.kind {
                if caller.facts.and_then(|facts| facts.exclusive_join_moves.get(&value_point))
                    .is_some_and(|proof| proof.call == call)
                    && points.get(value_point.0)?.successors.as_slice() == [output.id]
                    && output.possible_origins.as_ref() == Some(origins)
                    && matches!(exit.kind, CfgPointKind::ScopeExit)
                    && output.successors.as_slice() == [exit.id] && exit.successors.as_slice() == [end.id]
                    && matches!(end.kind, CfgPointKind::Return) && end.successors.is_empty()
                {
                    let search = projected_origin_uses(caller, call, origins, borrowed);
                    let aliases = std::cell::OnceCell::new();
                    validate_checked_receiver_uses(caller, points.iter().filter(|point|
                        point.possible_origins.as_ref().is_some_and(|possible| !possible.is_disjoint(&search))),
                        origins, origins, initial, call, next.id, None, Some(&aliases), mode,
                        Some((value_point, output.id, end.id)))?;
                    return Some(());
                }
            }
        }
    }

    // The forwarding call initializes the caller's sidecar exactly once;
    // these author-declared names move/copy only the checked address.
    let PlainNameIdentity::Lexical(returned) = caller.sites.prepared_plain_name(slot.expression)? else { return None; };
    let aliases = std::cell::OnceCell::new();
    let mut bound = next;
    loop {
        let CfgPointKind::Bind { binding } = &bound.kind else { return None; };
        if bound.possible_origins.as_ref() != Some(origins) || bound.scope != at.scope { return None; }
        let read = successor(bound)?;
        if read.possible_origins.as_ref() != Some(origins) || read.scope != at.scope
            || !matches!(&read.kind, CfgPointKind::Read { binding: actual } if actual == binding)
        { return None; }
        let use_point = successor(read)?;
        let after_move = if let CfgPointKind::Move { place, owner, ty } = &use_point.kind {
            if mode != ScalarReferenceMutability::Mutable || owner != binding || place.binding != *binding
                || !place.projections.is_empty() || use_point.scope != at.scope
                || !matches!(ty, ScalarType::CheckedReference { inner, mutability: ScalarReferenceMutability::Mutable } if ordinary_value(inner))
            { return None; }
            Some(successor(use_point)?)
        } else { None };
        let reached = after_move.unwrap_or(use_point);
        if binding == returned { return terminal(reached, read.id); }
        if (after_move.is_some()) != (mode == ScalarReferenceMutability::Mutable) { return None; }
        let CfgPointKind::Bind { binding: following } = &reached.kind else { return None; };
        if following.block_span != root.span || following.kind != ReferenceBindingKind::Declared
            || aliases.get_or_init(|| exact_receiver_alias_rows(caller))
                .get(&(following.block_span, following.declaration_span)).copied().flatten() != Some((binding, mode))
        { return None; }
        bound = reached;
    }
}

fn checked_projected_result_discard(
    caller: &Body<'_>, occurrence: OccurrenceOrdinal, call: CfgPointId, uses: Option<&CheckedReceiverUseIndex>,
    mode: ScalarReferenceMutability,
) -> Option<bool> {
    checked_projected_result_discard_with_caller_loans(caller, occurrence, call, uses, mode, &BTreeSet::new())
}

fn checked_projected_result_discard_with_caller_loans(
    caller: &Body<'_>, occurrence: OccurrenceOrdinal, call: CfgPointId, uses: Option<&CheckedReceiverUseIndex>,
    mode: ScalarReferenceMutability, borrowed: &BTreeSet<usize>,
) -> Option<bool> {
    let (origins, optional) = checked_projected_call_origins_with_caller_loans(caller, call, mode, borrowed)?;
    let observed = projected_origin_uses(caller, call, origins, borrowed);
    if let Some(uses) = uses {
        if !uses.discarded.contains(&occurrence)
            || !observed.iter().all(|origin| uses.origin_uses.get(origin).is_some_and(|points| points.as_slice() == [call]))
        { return None; }
    } else {
        if !caller.sites.declared_unsafe_calls.is_empty() { return None; }
        let mut evaluations = caller.sites.structure.blocks.iter().flat_map(|region| &region.items).filter(|item|
            matches!(item.kind, BlockItemKind::Evaluation { expression } if expression == occurrence));
        evaluations.next()?;
        if evaluations.next().is_some() || caller.cfg.points.iter().any(|point|
            matches!(point.kind, CfgPointKind::Evaluate(ScalarExpression::RawAddress { .. }))
            || point.id != call && point.possible_origins.as_ref().is_some_and(|values| !values.is_disjoint(&observed)))
        { return None; }
    }
    Some(optional || !borrowed.is_empty())
}

fn checked_read_operands<'a>(caller: &'a Body<'_>) -> impl Iterator<Item = (OccurrenceOrdinal, OccurrenceOrdinal)> + 'a {
    caller.sites.structure.edges.iter().filter_map(|(&(parent, edge), &child)| match (parent, edge, child) {
        (OccurrenceParent::Place(place), OccurrenceEdge::DereferencePointer, OccurrenceNode::Expression(operand))
            if caller.sites.structure.checked_types.places.get(&place).is_some_and(ordinary_value) =>
            Some((operand, place)),
        _ => None,
    })
}

fn checked_projected_immediate_read(
    caller: &Body<'_>, occurrence: OccurrenceOrdinal, call: CfgPointId, uses: Option<&CheckedReceiverUseIndex>,
    mode: ScalarReferenceMutability,
) -> Option<(usize, bool)> {
    if uses.is_none() && !wholly_checked_receiver_body(caller) { return None; }
    let (origins, optional) = checked_projected_call_origins(caller, call, mode)?;
    let at = caller.cfg.points.get(call.0)?;
    let [read] = at.successors.as_slice() else { return None; };
    let read = caller.cfg.points.get(read.0)?;
    let CfgPointKind::ReadPlace { place: ScalarPlace::Dereference { pointer, .. }, pointer_point: Some(found),
        reads_origin: false, .. } = &read.kind else { return None; };
    let CfgPointKind::Call { expression, output: 0, .. } = &at.kind else { return None; };
    if *found != call || pointer.as_ref() != expression || read.scope != at.scope { return None; }
    let place = if let Some(uses) = uses {
        uses.immediate_places.get(&occurrence).copied().flatten()?
    } else {
        let mut prepared = checked_read_operands(caller).filter_map(|(operand, place)| (operand == occurrence).then_some(place));
        let place = prepared.next()?;
        if prepared.next().is_some() { return None; }
        place
    };
    let legitimate = |point: &ReferenceFlowPoint| {
        if point.id == call || point.id == read.id { return true; }
        if !point.possible_origins.as_ref().is_some_and(|actual| actual.is_subset(origins)) { return false; }
        match point.kind {
            CfgPointKind::ReturnOutput { output, value_point, checked: false } =>
                value_point == read.id && read.successors.as_slice() == [point.id]
                    && caller.sites.boundary.root_outputs.get(output).is_some_and(|slot| ordinary_value(&slot.ty)),
            CfgPointKind::Return => {
                let [.., output, exit, terminal] = caller.cfg.points.as_slice() else { return false; };
                terminal.id == point.id && terminal.successors.is_empty()
                    && matches!(output.kind, CfgPointKind::ReturnOutput { value_point, checked: false, .. } if value_point == read.id)
                    && matches!(exit.kind, CfgPointKind::ScopeExit) && output.successors.as_slice() == [exit.id]
                    && exit.successors.as_slice() == [point.id] && read.successors.as_slice() == [output.id]
            }
            _ => false,
        }
    };
    let safe = if let Some(uses) = uses {
        origins.iter().all(|origin| uses.origin_uses.get(origin).is_some_and(|points|
            points.iter().all(|id| caller.cfg.points.get(id.0).is_some_and(&legitimate))))
    } else {
        caller.cfg.points.iter().filter(|point| point.possible_origins.as_ref().is_some_and(|set| !set.is_disjoint(origins))).all(legitimate)
    };
    safe.then_some((place.0, optional))
}

type CheckedReceiverAliasRows<'a> =
    HashMap<(ByteSpan, ByteSpan), Option<(&'a ReferenceBindingId, ScalarReferenceMutability)>>;

fn exact_receiver_alias_rows<'a>(caller: &Body<'a>) -> CheckedReceiverAliasRows<'a> {
    let mut rows = HashMap::new();
    for region in &caller.sites.structure.blocks {
        for (source, declaration, _, mode) in region.items.iter().filter_map(exact_checked_receiver_item) {
            let Some(PlainNameIdentity::Lexical(binding)) = caller.sites.prepared_plain_name(source) else { continue; };
            rows.entry((region.span, declaration)).and_modify(|found| *found = None).or_insert(Some((binding, mode)));
        }
    }
    rows
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ExclusiveCheckedJoin {
    pub(super) call: CfgPointId,
    pub(super) terminals: [CfgPointId; 2],
    pub(super) local: [Option<ReferenceOriginId>; 2],
    pub(super) discarded: bool,
}

fn exclusive_join_branch(
    caller: &Body<'_>, exit: &ReferenceFlowPoint, terminal: CfgPointId,
) -> Option<(CfgPointId, usize)> {
    if !matches!(exit.kind, CfgPointKind::ScopeExit) { return None; }
    let [join] = exit.successors.as_slice() else { return None; };
    let proof = caller.facts?.exclusive_join_moves.get(join)?;
    if !matches!(caller.cfg.points.get(join.0)?.kind, CfgPointKind::Join) { return None; }
    Some((*join, proof.terminals.iter().position(|&point| point == terminal)?))
}

fn validate_checked_receiver_uses<'a, 'b>(
    caller: &Body<'b>, points: impl Iterator<Item = &'a ReferenceFlowPoint>,
    origins: &BTreeSet<ReferenceOriginId>, originals: &BTreeSet<ReferenceOriginId>, binding: &ReferenceBindingId, call: CfgPointId, bind: CfgPointId,
    enclosing: Option<ByteSpan>, alias_rows: Option<&std::cell::OnceCell<CheckedReceiverAliasRows<'b>>>,
    mode: ScalarReferenceMutability,
    forwarded_join: Option<(CfgPointId, CfgPointId, CfgPointId)>,
) -> Option<BTreeSet<CfgPointId>> {
    let mut uses = BTreeSet::new();
    let mut loaded_outputs = BTreeSet::new();
    let mut aliases = HashSet::new();
    let mut moved_holders = HashSet::new();
    let mut alias_binds = HashSet::new();
    let mut joined_moves = BTreeMap::<CfgPointId, [bool; 2]>::new();
    let mut joined_alternatives = BTreeSet::new();
    let mut shared_descendants = BTreeSet::new();
    let mut reached_forwarded_join = false;
    let is_exclusive_holder = |actual: &ReferenceBindingId, moved: &HashSet<&ReferenceBindingId>|
        mode == ScalarReferenceMutability::Mutable && (actual == binding || moved.contains(actual));
    for point in points {
        if point.id == call || point.id == bind { continue; }
        let Some(actual_origins) = point.possible_origins.as_ref().filter(|actual| !actual.is_disjoint(origins))
            else { continue; };
        if enclosing.is_some_and(|span|
            point.source_span.range.start < span.start || point.source_span.range.end > span.end
            || matches!(point.kind, CfgPointKind::ReturnOutput { .. } | CfgPointKind::Return)) { return None; }
        if let Some(moves) = joined_moves.remove(&point.id) {
            let proof = caller.facts?.exclusive_join_moves.get(&point.id)?;
            // A direct caller loan contributes an address, with no ownership
            // receipt. Keep the call's backing obligation with its owner.
            for ((moved, local), terminal) in moves.into_iter().zip(proof.local).zip(proof.terminals) {
                if let Some(local) = local {
                    if moved || !actual_origins.contains(&local) { return None; }
                    joined_alternatives.insert(local);
                } else if !moved {
                    // The other branch moves a different, independently
                    // checked result. That call is responsible for its own
                    // backing obligation.
                    let other = caller.cfg.points.get(terminal.0)?.possible_origins.as_ref()?;
                    if !other.is_disjoint(origins) || !other.is_subset(actual_origins) { return None; }
                    joined_alternatives.extend(other.iter().copied());
                }
            }
            if !originals.is_subset(actual_origins)
                || !actual_origins.iter().all(|id| originals.contains(id) || joined_alternatives.contains(id))
            { return None; }
            if proof.discarded {
                // Only the address is discarded. Each initialized backing
                // remains owned by its caller's original lexical receiver.
                continue;
            }
            if forwarded_join.is_some_and(|(join, _, _)| join == point.id) {
                if actual_origins != originals { return None; }
                reached_forwarded_join = true;
                continue;
            }
            let [destination] = point.successors.as_slice() else { return None; };
            let destination = caller.cfg.points.get(destination.0)?;
            if destination.scope != point.scope { return None; }
            if let Some((join, branch)) = exclusive_join_branch(caller, destination, point.id) {
                joined_moves.entry(join).or_default()[branch] = true;
                continue;
            }
            let CfgPointKind::Bind { binding: alias } = &destination.kind else { return None; };
            if alias.kind != ReferenceBindingKind::Declared || alias.source != binding.source
                || alias.function_span != binding.function_span
                || destination.possible_origins.as_ref() != Some(actual_origins)
                || !aliases.insert(alias) || !alias_binds.insert(destination.id)
            { return None; }
            moved_holders.insert(alias);
            continue;
        }
        if !matches!(point.kind, CfgPointKind::ReborrowThrough { .. })
            && !actual_origins.iter().all(|id| origins.contains(id) || joined_alternatives.contains(id) || shared_descendants.contains(id))
        {
            return None;
        }
        if reached_forwarded_join
            && forwarded_join.is_some_and(|(_, output, end)| point.id == output || point.id == end)
        {
            if actual_origins != originals { return None; }
            continue;
        }
        if let CfgPointKind::Bind { binding: alias } = &point.kind {
            if !alias_binds.remove(&point.id) || !aliases.contains(alias) { return None; }
            continue;
        }
        if let CfgPointKind::ReborrowThrough { mode: ScalarReferenceMutability::Shared,
            place: ScalarPlace::Dereference { .. }, pointer_point } = &point.kind {
            if mode != ScalarReferenceMutability::Mutable || !actual_origins.is_disjoint(originals) { return None; }
            let read = caller.cfg.points.get(pointer_point.0)?;
            if !matches!(&read.kind, CfgPointKind::Read { binding: actual } if is_exclusive_holder(actual, &moved_holders))
                || read.successors.as_slice() != [point.id] || read.scope != point.scope { return None; }
            let parents = read.possible_origins.as_ref()?;
            for &child in actual_origins {
                let child_fact = caller.cfg.facts.get(child.0)?;
                let child_loan = match child_fact {
                    ReferenceOrigin::Fresh { loan, .. } | ReferenceOrigin::BorrowedFrom { loan, .. } => loan,
                    _ => return None,
                };
                let parent = child_loan.parent.as_deref()?;
                if child_loan.mode != ScalarReferenceMutability::Shared || parent.mode != ScalarReferenceMutability::Mutable
                    || child_loan.origin_place.binding != parent.origin_place.binding
                    || !parents.iter().any(|id| {
                        if !originals.contains(id) && !joined_alternatives.contains(id) { return false; }
                        let Some(parent_fact) = caller.cfg.facts.get(id.0) else { return false; };
                        let parent_matches = matches!(parent_fact,
                            ReferenceOrigin::Fresh { loan, .. } | ReferenceOrigin::BorrowedFrom { loan, .. } if loan == parent);
                        parent_matches && super::is_deferred_reborrow_child(parent_fact, child_fact, child_loan)
                    })
                { return None; }
                shared_descendants.insert(child);
            }
            let [next] = point.successors.as_slice() else { return None; };
            let next = caller.cfg.points.get(next.0)?;
            let CfgPointKind::Bind { binding: child } = &next.kind else { return None; };
            if child.kind != ReferenceBindingKind::Declared || child.source != binding.source
                || child.function_span != binding.function_span
                || child.block_span.start < binding.block_span.start || child.block_span.end > binding.block_span.end
                || next.scope != point.scope || next.possible_origins.as_ref() != Some(actual_origins)
                || !aliases.insert(child) || !alias_binds.insert(next.id) { return None; }
            continue;
        }
        if matches!(point.kind, CfgPointKind::ReborrowThrough { .. }) { return None; }
        if let CfgPointKind::ReturnOutput { output, value_point, checked: false } = point.kind {
            // Returning the scalar loaded at an exact authorized use does
            // not export the loan, even if CFG provenance follows the load.
            if !uses.contains(&value_point) || caller.sites.boundary.root_outputs.get(output)
                .is_none_or(|slot| !ordinary_value(&slot.ty)) || !caller.cfg.points.get(value_point.0)?
                    .successors.contains(&point.id)
            { return None; }
            loaded_outputs.insert(point.id);
            continue;
        }
        if matches!(point.kind, CfgPointKind::Return) {
            // The terminal records the loan's provenance as well, even
            // though returning a loaded ordinary scalar transports no
            // address. Check the actual lexical exit and its output.
            let [.., output, exit, terminal] = caller.cfg.points.as_slice() else { return None; };
            if terminal.id != point.id || !terminal.successors.is_empty()
                || !matches!(exit.kind, CfgPointKind::ScopeExit) || exit.successors.as_slice() != [point.id]
                || output.successors.as_slice() != [exit.id] || !loaded_outputs.contains(&output.id)
            { return None; }
            continue;
        }
        if let CfgPointKind::ReadPlace { pointer_point: Some(pointer), reads_origin: false, .. } = &point.kind {
            let read = caller.cfg.points.get(pointer.0)?;
            if !matches!(&read.kind, CfgPointKind::Read { binding: actual } if actual == binding || aliases.contains(actual))
                || read.successors.as_slice() != [point.id]
            { return None; }
            // This is a typed checked dereference, not an unchecked
            // address read. D-0033 still guards null at the use, even
            // when the original-sidecar release is optional.
            uses.insert(point.id);
            continue;
        }
        if let CfgPointKind::AssignThrough { place: ScalarPlace::Dereference { .. }, pointer_point, rhs_point, .. } = &point.kind {
            let read = caller.cfg.points.get(pointer_point.0)?;
            if !matches!(&read.kind, CfgPointKind::Read { binding: actual } if is_exclusive_holder(actual, &moved_holders))
                || read.successors.as_slice() != [point.id]
                || caller.cfg.points.get(rhs_point.0)?.possible_origins.as_ref().is_some_and(|origins| !origins.is_empty())
            { return None; }
            continue;
        }
        let CfgPointKind::Read { binding: actual } = &point.kind else { return None; };
        if actual != binding && !aliases.contains(actual) { return None; }
        let [next] = point.successors.as_slice() else { return None; };
        let next = caller.cfg.points.get(next.0)?;
        let move_destination = if let CfgPointKind::Move { place, ty, owner } = &next.kind {
            if !is_exclusive_holder(actual, &moved_holders) || place.binding != *actual || owner != actual
                || !place.projections.is_empty() || next.scope != point.scope
                || !matches!(ty, ScalarType::CheckedReference { inner, mutability: ScalarReferenceMutability::Mutable } if ordinary_value(inner))
                || !actual_origins.iter().all(|id| originals.contains(id) || joined_alternatives.contains(id))
            { return None; }
            let [destination] = next.successors.as_slice() else { return None; };
            Some(caller.cfg.points.get(destination.0)?)
        } else { None };
        let alias_point = move_destination.unwrap_or(next);
        if let CfgPointKind::Bind { binding: alias } = &alias_point.kind {
            let rows = alias_rows?.get_or_init(|| exact_receiver_alias_rows(caller));
            let expected_mode = if move_destination.is_some() { ScalarReferenceMutability::Mutable } else { ScalarReferenceMutability::Shared };
            if move_destination.is_none() && is_exclusive_holder(actual, &moved_holders)
                || alias.kind != ReferenceBindingKind::Declared || alias.source != binding.source
                || alias.function_span != binding.function_span
                || alias.block_span.start < binding.block_span.start || alias.block_span.end > binding.block_span.end
                || alias_point.scope != point.scope || alias_point.possible_origins.as_ref() != Some(actual_origins)
                || rows.get(&(alias.block_span, alias.declaration_span)).copied().flatten() != Some((actual, expected_mode))
                || !aliases.insert(alias) || !alias_binds.insert(alias_point.id)
            { return None; }
            if move_destination.is_some() { moved_holders.insert(alias); }
            continue;
        }
        if let Some(exit) = move_destination {
            if exit.scope != point.scope || !originals.is_subset(actual_origins) { return None; }
            let (join, branch) = exclusive_join_branch(caller, exit, point.id)?;
            joined_moves.entry(join).or_default()[branch] = true;
            continue;
        }
        if matches!(&next.kind, CfgPointKind::ReadPlace { pointer_point: Some(pointer), reads_origin: false, .. } if *pointer == point.id)
            || mode == ScalarReferenceMutability::Mutable
                && (matches!(&next.kind, CfgPointKind::AssignThrough { pointer_point, .. } if *pointer_point == point.id)
                    || matches!(&next.kind, CfgPointKind::ReborrowThrough { pointer_point, .. } if *pointer_point == point.id))
        {
            continue;
        }
        let [compare] = next.successors.as_slice() else { return None; };
        let null = next.possible_origins.as_ref().and_then(|origins|
            origins.first().copied().filter(|_| origins.len() == 1))?;
        if !matches!(caller.cfg.facts.get(null.0), Some(ReferenceOrigin::Null { span }) if *span == next.source_span.range) {
            return None;
        }
        let compare = caller.cfg.points.get(compare.0)?;
        if !matches!(&compare.kind, CfgPointKind::Evaluate(ScalarExpression::Binary {
            operator: BinaryOperator::Equal | BinaryOperator::NotEqual, left, right, ..
        }) if expression_span(left) == point.source_span.range && expression_span(right) == next.source_span.range)
        { return None; }
    }
    (alias_binds.is_empty() && joined_moves.is_empty()
        && (forwarded_join.is_none() || reached_forwarded_join)).then_some(uses)
}

#[derive(Clone, Copy)]
struct LiteralArrayPair {
    caller: BodyKey,
    callee: BodyKey,
    established_alternate: Option<(BodyKey, LiteralArrayBind, OccurrenceOrdinal)>,
    original: LiteralArrayBind,
    fresh: LiteralArrayBind,
    final_output: OccurrenceOrdinal,
    write: LiteralArrayWrite,
    exit: CfgPointId,
    block: BlockOrdinal,
    unit: Option<LiteralArrayUnit>,
}

#[derive(Clone, Copy, Default)]
struct LiteralArrayParameters<'a> {
    caller: &'a [ParameterSlot],
    callee: &'a [ParameterSlot],
    signature: &'a [ScalarType],
}

struct LiteralArrayEnrollment {
    caller: BodyKey,
    exit: CfgPointId,
    block: BlockOrdinal,
    replacement: ClosedLiteralArray,
    new_leaf: Option<(BodyKey, ClosedLiteralArray)>,
}

fn preflight_literal_array_pair(
    result: &ClosedAggregates,
    pair: LiteralArrayPair,
    parameters: LiteralArrayParameters<'_>,
) -> Option<LiteralArrayEnrollment> {
    let LiteralArrayPair { caller, callee, established_alternate, original, fresh, final_output, write, exit, block, unit } = pair;
    if caller == callee || result.bodies.contains_key(&caller) || write.rhs == write.writer {
        return None;
    }
    let same_parameters = match (write.argument, parameters.caller, parameters.callee, parameters.signature) {
        (None, [], [], []) => fresh.extent != FreshArrayExtent::Formal,
        (Some(_), [caller], [callee], [actual]) =>
            caller.ordinal == 0 && callee.ordinal == 0 && ordinary_value(actual)
                && &caller.ty == actual && &callee.ty == actual
                && (fresh.extent != FreshArrayExtent::Formal || *actual == ScalarType::U64),
        _ => false,
    };
    if !same_parameters {
        return None;
    }
    let FreshArrayExtent::Literal(original_elements) = original.extent else { return None };
    let extent_for = |extent: FreshArrayExtent, write: LiteralArrayWrite| match extent {
        FreshArrayExtent::Literal(elements) => Some(ReplacementArrayExtent::Literal(elements)),
        FreshArrayExtent::Formal => write.argument.map(|argument|
            ReplacementArrayExtent::Argument { occurrence: argument.occurrence.0 }),
    };
    let replacement_extent = extent_for(fresh.extent, write)?;
    let other_writer = if let Some(other) = unit.and_then(|unit| unit.other_write) {
        if other.rhs == other.writer || other.rhs == write.rhs || other.writer == write.writer
            || other.producer == write.producer || other.destination == write.destination
            || other.argument.is_some() != write.argument.is_some()
            || write.argument.zip(other.argument).is_some_and(|(a, b)|
                a.read == b.read || a.occurrence == b.occurrence)
            || !unit.is_some_and(|unit| unit.writer_side == ArrayWriterSide::Then && unit.retained.is_some())
        {
            return None;
        }
        let extent = established_alternate.map_or(fresh.extent, |(_, allocation, _)| allocation.extent);
        let extent = extent_for(extent, other)?;
        Some(ClosedLiteralArrayWrite { call: other.producer.0, destination: other.destination.0, extent })
    } else {
        None
    };
    let to_receipt = |allocation: LiteralArrayBind| OriginalArrayReceipt {
        origin: allocation.bind,
        allocation: (allocation.position.block.0, allocation.position.item),
    };
    let leaf_plan = |allocation: LiteralArrayBind, output: OccurrenceOrdinal| ClosedLiteralArray::FreshLeaf {
        receipt: to_receipt(allocation), length_occurrence: allocation.length_occurrence.0,
        extent: allocation.extent, output: output.0,
    };
    let producer = leaf_plan(fresh, final_output);
    let existing_primary = result.bodies.get(&callee);
    let new_leaf = if let Some((alternate, allocation, output)) = established_alternate {
        if caller == alternate || callee == alternate || other_writer.is_none()
            || !matches!(fresh.extent, FreshArrayExtent::Literal(_))
            || !matches!(allocation.extent, FreshArrayExtent::Literal(_))
            || existing_primary.and_then(|plan| plan.literal_array) != Some(producer)
            || result.bodies.get(&alternate).and_then(|plan| plan.literal_array) != Some(leaf_plan(allocation, output))
        {
            return None;
        }
        None
    } else {
        match existing_primary {
            Some(existing) if existing.literal_array == Some(producer) => None,
            Some(_) => return None,
            None => Some((callee, producer)),
        }
    };
    let replacement = ClosedLiteralArray::Replacement {
        original: to_receipt(original), original_length_occurrence: original.length_occurrence.0,
        original_elements,
        call: write.producer.0, destination: write.destination.0, exit, block: block.0,
        extent: replacement_extent,
        unit: unit.map(|unit| ClosedLiteralArrayUnit {
            expression: unit.expression.0, writer_block: unit.writer_block.0, writer_side: unit.writer_side,
            retained_block: unit.retained.map(|retained| retained.block.0),
            other_writer,
        }),
    };
    Some(LiteralArrayEnrollment { caller, exit, block, replacement, new_leaf })
}

fn enroll_literal_array_pair(
    result: &mut ClosedAggregates,
    pair: LiteralArrayPair,
    parameters: LiteralArrayParameters<'_>,
) {
    // No fallible checks or intervening mutations after preflight: commit both
    // body plans and the sole scope cleanup together.
    let Some(LiteralArrayEnrollment { caller, exit, block, replacement, new_leaf }) =
        preflight_literal_array_pair(result, pair, parameters)
    else { return };
    if let Some((callee, producer)) = new_leaf {
        result.bodies.entry(callee).or_default().literal_array = Some(producer);
    }
    let plan = result.bodies.entry(caller).or_default();
    plan.scope_exits.insert(block.0, exit);
    plan.literal_array = Some(replacement);
}

// This is deliberately an effect-free whole formal identity, not a
// constructor. Its return is the incoming descriptor bit-for-bit.
fn array_descriptor_identity(body: &Body<'_>) -> Option<(Option<ByteSpan>, bool)> {
    let facts = body.facts?;
    let ([formal], [output]) = (body.sites.boundary.parameters.as_slice(), body.sites.boundary.results.as_slice())
    else { return None };
    // Only a singleton direct read of zero on the incoming byte-array owner.
    // Nonzero/dynamic offsets and writes need a separate signed-domain proof.
    let direct_index = |point: &ReferenceFlowPoint| matches!(&point.kind,
        CfgPointKind::ReadPlace { pointer_point: None, candidates, .. }
            if matches!(candidates.as_slice(), [place]
                if place.binding.declaration_span == formal.span
                    && matches!(place.projections.as_slice(), [ReferencePlaceProjection::Index(
                        ScalarExpression::Integer { value, .. })] if *value == 0.into())));
    let indexed = matches!(&formal.ty, ScalarType::RuntimeArray { element, .. }
        if **element == ScalarType::U8)
        && body.cfg.initial_points.iter().filter(|point| direct_index(point)).count() == 1;
    let observing = facts.array_formal_extent_required || indexed;
    (body.is_monomorphic && body.cfg.initial_points.len() <= if observing { 24 } else { 8 }
        && same_runtime_array_type(&formal.ty, &output.ty)
        && !facts.array_invalid && facts.array_calls.is_empty()
        && facts.array_returns.len() == 1
        && facts.array_returns.first().and_then(Option::as_ref).is_some_and(|path|
            path.dependencies.is_empty() && path.tail_call.is_none() && path.last_producer.is_none())
        && body.cfg.initial_points.iter().all(|point| match &point.kind {
            CfgPointKind::Entry | CfgPointKind::ScopeEnter | CfgPointKind::ScopeExit | CfgPointKind::Return
            | CfgPointKind::ReturnOutput { output: 0, checked: false, .. } => true,
            CfgPointKind::Read { binding } => binding.declaration_span == formal.span,
            CfgPointKind::Move { place, owner, .. } =>
                &place.binding == owner && owner.declaration_span == formal.span && place.projections.is_empty(),
            CfgPointKind::Borrow { place, loan } if observing => place.binding.declaration_span == formal.span
                && place.projections.is_empty() && loan.mode == ScalarReferenceMutability::Shared
                && point.successors.as_slice().first().is_some_and(|next|
                    matches!(&body.cfg.initial_points[next.0].kind, CfgPointKind::Call {
                        target: ResolvedCallTarget::Core(CoreOperationId::ArrayLen), argument_points, ..
                    } if argument_points.as_slice() == [point.id])),
            CfgPointKind::Call { output: 0, target: ResolvedCallTarget::Core(CoreOperationId::ArrayLen), argument_points, .. }
                if observing => matches!(argument_points.as_slice(), [borrow]
                    if matches!(&body.cfg.initial_points[borrow.0].kind, CfgPointKind::Borrow { place, .. }
                        if place.binding.declaration_span == formal.span && place.projections.is_empty())),
            CfgPointKind::Call { output: 0, target: ResolvedCallTarget::Core(CoreOperationId::SystemPanic), argument_points, .. }
                if observing => argument_points.is_empty(),
            CfgPointKind::Branch { .. } | CfgPointKind::Join if observing => true,
            CfgPointKind::Evaluate(value) if observing => neutral_scalar_evaluation(value),
            CfgPointKind::ReadPlace { .. } if indexed => direct_index(point),
            _ => false,
        })).then_some((observing.then_some(formal.span), indexed))
}

#[derive(Clone, Copy)]
enum ArrayDescriptorRoute {
    Identity(Option<ByteSpan>, bool),
    Forward { call: OccurrenceOrdinal, point: CfgPointId },
}

fn array_descriptor_route(body: &Body<'_>) -> Option<ArrayDescriptorRoute> {
    if let Some((observer, indexed)) = array_descriptor_identity(body) {
        return Some(ArrayDescriptorRoute::Identity(observer, indexed));
    }
    let facts = body.facts?;
    let ([formal], [output]) = (body.sites.boundary.parameters.as_slice(), body.sites.boundary.results.as_slice())
    else { return None };
    if !body.is_monomorphic
        || facts.array_formal_extent_required || facts.array_invalid
        || !same_runtime_array_type(&formal.ty, &output.ty) || facts.array_calls.len() != 1
    {
        return None;
    }
    let (&point, &(call, moved, ref binding)) = facts.array_calls.first_key_value()?;
    let call_point = body.cfg.initial_points.get(point.0)?;
    let CfgPointKind::Call { output: 0, target: ResolvedCallTarget::ModuleCallable {
        concrete: ConcreteCallSelection::Declaration, ..
    }, argument_points, .. } = &call_point.kind else { return None };
    let [read] = argument_points.as_slice() else { return None };
    let [output] = call_point.successors.as_slice() else { return None };
    let points = &body.cfg.initial_points;
    (binding.declaration_span == formal.span
        && matches!(&points[read.0].kind, CfgPointKind::Read { binding: actual } if actual == binding)
        && points[read.0].successors.as_slice() == [moved]
        && matches!(&points[moved.0].kind, CfgPointKind::Move { place, owner, .. }
            if owner == binding && place.binding == *binding && place.projections.is_empty())
        && points[moved.0].successors.as_slice() == [point]
        && matches!(&points[output.0].kind, CfgPointKind::ReturnOutput { output: 0, value_point, checked: false } if *value_point == point)
        && points.iter().all(|node| match &node.kind {
            CfgPointKind::Entry | CfgPointKind::ScopeEnter | CfgPointKind::ScopeExit | CfgPointKind::Return => true,
            _ => [*read, moved, point, *output].contains(&node.id),
        })).then_some(ArrayDescriptorRoute::Forward { call, point })
}

#[derive(Clone, Copy)]
enum OwningDescriptorDestination {
    Rebind { place: usize, observation: Option<usize> },
    Local { declaration: ByteSpan, replace: Option<(CfgPointId, usize)> },
}

fn seal_array_descriptor_identities(
    ordinary: &OrdinaryCohorts,
    requests: &[(BodyKey, &Body<'_>, OccurrenceOrdinal)],
    widened_receives: &[(BodyKey, &Body<'_>, CfgPointId, OccurrenceOrdinal, ByteSpan, ByteSpan, Option<(CfgPointId, usize)>)],
    declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    routes: &BTreeMap<BodyKey, ArrayDescriptorRoute>,
    bodies: &BTreeMap<BodyKey, Body<'_>>,
    result: &mut ClosedAggregates,
) {
    if requests.is_empty() && widened_receives.is_empty() && !bodies.values().any(|body|
        body.facts.is_some_and(|facts| !facts.rebound_extent_dependencies.is_empty())) { return; }
    // A caller can carry the descriptor without asking for its length. It joins
    // an already-required ABI; it cannot initiate an otherwise unrelated change.
    let observations: HashMap<_, _> = requests.iter().map(|(key, _, obs)| (*key, obs.0)).collect();
    let mut candidates = HashMap::new();
    for (&caller, body) in bodies {
        let Some(facts) = body.facts else { continue };
        if !body.is_monomorphic || caller.2.is_some() { continue; }
        for (call, binding, destination) in facts.array_rebinds.values() {
            let observation = observations.get(&caller).copied().filter(|_|
                facts.literal_array_extent_owner == Some(binding.declaration_span));
            let Some(&(ordinal, moved, ref source)) = facts.array_calls.get(call) else { continue };
            let points = &body.cfg.initial_points;
            let Some(target) = target_body(declarations, body.cfg, *call).filter(|target| routes.contains_key(target))
            else { continue };
            let proved_local = result.bodies.get(&caller).is_some_and(|plan| plan.literal_array.is_some());
            if source != binding || !body.cfg.allocations.contains(binding) || proved_local
                || !matches!(&points[call.0].kind, CfgPointKind::Call { argument_points, .. }
                    if matches!(argument_points.as_slice(), [read]
                        if matches!(&points[read.0].kind, CfgPointKind::Read { binding: actual } if actual == binding)
                            && points[read.0].successors.as_slice() == [moved]))
                || !matches!(&points[moved.0].kind, CfgPointKind::Move { place, owner, .. }
                    if owner == binding && place.binding == *binding && place.projections.is_empty())
                || points[moved.0].successors.as_slice() != [*call]
            {
                continue;
            }
            candidates.insert((caller, ordinal.0), (target, binding.declaration_span,
                OwningDescriptorDestination::Rebind { place: destination.0, observation }));
        }
    }
    for &(caller, body, point, call, owner, receiver, replace) in widened_receives {
        if !body.is_monomorphic || caller.2.is_some() { continue; }
        let Some(target) = target_body(declarations, body.cfg, point).filter(|target| routes.contains_key(target))
        else { continue; };
        candidates.insert((caller, call.0), (target, owner, OwningDescriptorDestination::Local { declaration: receiver, replace }));
    }
    if candidates.is_empty() { return; }
    let sealed = closed_descriptor_routes(ordinary, routes, |key| !result.bodies.contains_key(&key), |key, route| match *route {
        ArrayDescriptorRoute::Identity(..) => None,
        ArrayDescriptorRoute::Forward { call, point } => Some((call, target_body(declarations, bodies[&key].cfg, point))),
    }, |caller, call| candidates.get(&(caller, call)).map(|&(target, _, dest)|
        (target, !matches!(dest, OwningDescriptorDestination::Rebind { observation: None, .. })
            || bodies[&caller].facts.is_some_and(|facts|
                facts.rebound_extent_dependencies.values().any(|calls| calls.contains(&call))))));
    for key in sealed {
        let definition = result.bodies.entry(key).or_default();
        definition.array_descriptor_identity = true;
        match routes[&key] {
            ArrayDescriptorRoute::Identity(observer, indexed) => {
                definition.array_descriptor_observer = observer;
                definition.array_descriptor_index_observer = indexed;
            }
            ArrayDescriptorRoute::Forward { call, .. } => definition.array_descriptor_forward = Some(call.0),
        }
        let uses = ordinary.transport_uses[&key].as_ref().expect("complete descriptor call census");
        for &(caller, call) in uses {
            if let Some(&(_, binding, destination)) = candidates.get(&(caller, call)) {
                let plan = result.bodies.entry(caller).or_default();
                plan.array_descriptor_calls.insert(call);
                match destination {
                    OwningDescriptorDestination::Rebind { place, observation } => {
                        plan.same_array_rebinds.insert(call, place);
                        plan.array_descriptor_rebinds.insert(call, (binding, place));
                        if let Some(observation) = observation {
                            plan.replacement_extent_observation = Some(observation);
                            plan.observed_rebound_owner = Some(binding);
                        }
                    }
                    OwningDescriptorDestination::Local { declaration: receiver, replace } => {
                        plan.widened_owning_receives.insert(call, (binding, receiver, replace));
                    }
                }
            }
        }
    }
}

impl AggregateFlowFacts {
    pub(super) fn rebound_extent_dependencies(
        &self, cfg: &ScalarReferenceCfg, owners: &HashSet<ReferenceBindingId>,
    ) -> Vec<(CfgPointId, OccurrenceOrdinal, BTreeSet<usize>)> {
        if owners.is_empty() || self.array_installs.is_empty() { return Vec::new(); }
        let points = &cfg.points;
        let mut predecessors = vec![Vec::new(); points.len()];
        for point in points {
            for next in &point.successors {
                predecessors[next.0].push(point.id);
            }
        }
        points.iter().filter_map(|point| {
            let CfgPointKind::Call { target: ResolvedCallTarget::Core(CoreOperationId::ArrayLen),
                argument_points, .. } = &point.kind else { return None };
            if self.literal_array_extent_output.is_some_and(|(call, _)| call == point.id) {
                return None;
            }
            let [borrow] = argument_points.as_slice() else { return None };
            let CfgPointKind::Borrow { place, .. } = &points[borrow.0].kind else { return None };
            let owner = &place.binding;
            if !place.projections.is_empty() || !owners.contains(owner) || !cfg.allocations.contains(owner) {
                return None;
            }
            let mut seen = HashSet::new();
            let mut pending = vec![*borrow];
            let mut dependencies = BTreeSet::new();
            while let Some(id) = pending.pop() {
                if !seen.insert(id) { continue; }
                match &points[id.0].kind {
                    CfgPointKind::Bind { binding } if binding == owner => continue,
                    CfgPointKind::Assign { target, rhs_point, .. }
                        if &target.binding == owner && target.projections.is_empty() => {
                        let &(call, _, ref source) = self.array_calls.get(rhs_point)?;
                        if source != owner || !self.array_installs.contains_key(&id) { return None; }
                        dependencies.insert(call.0);
                    }
                    // Before reference solving, even unresolved indirect stores
                    // and backing invalidations cannot establish this receipt.
                    CfgPointKind::AssignThrough { .. } | CfgPointKind::Invalidate { .. } => return None,
                    _ => {}
                }
                pending.extend(&predecessors[id.0]);
            }
            let occurrence = self.array_length_calls.get(&point.id).copied()?;
            (!dependencies.is_empty()).then_some((point.id, occurrence, dependencies))
        }).collect()
    }
}

pub(super) fn grouped_scratch_extent_proof(
    flow: &AggregateFlowFacts,
    cfg: &ScalarReferenceCfg,
    sites: &FunctionCallSites,
    source: &SourceIdentity,
    declaration: ByteSpan,
) -> bool {
    let [owner, scratch, rest @ ..] = sites.boundary.parameters.as_slice() else { return false };
    let Some(formal) = flow.array_formal.as_ref().filter(|binding| binding.declaration_span == owner.span) else {
        return false;
    };
    if !matches!(&owner.ty, ScalarType::RuntimeArray { element, .. } if **element == ScalarType::U8)
        || !matches!(&scratch.ty, ScalarType::CheckedReference {
            mutability: ScalarReferenceMutability::Mutable, inner,
        } if **inner == ScalarType::U8)
        || !rest.iter().all(|parameter| array_neutral_scalar(&parameter.ty))
        || !sites.callable_escapes.is_empty() || !sites.structure.module_storage_uses.is_empty()
        || !sites.allocation_length_call_targets.is_empty()
    {
        return false;
    }
    let resolved_scratch = |point: CfgPointId| {
        cfg.points.get(point.0).and_then(|point| point.possible_origins.as_ref())
            .is_some_and(|origins| !origins.is_empty() && origins.iter().all(|id| matches!(
                cfg.facts.get(id.0), Some(ReferenceOrigin::BorrowedFrom { parameter: 1, loan })
                    if loan.origin_place.binding.declaration_span == scratch.span
            )))
    };
    cfg.points.iter().all(|point| match &point.kind {
        CfgPointKind::Entry | CfgPointKind::ScopeEnter | CfgPointKind::ScopeExit
        | CfgPointKind::CaptureAssignmentPrevious { .. } | CfgPointKind::Bind { .. }
        | CfgPointKind::Branch { .. } | CfgPointKind::Join | CfgPointKind::Read { .. }
        | CfgPointKind::ReturnOutput { checked: false, .. } | CfgPointKind::Return
        | CfgPointKind::ConditionalOutput { .. } => true,
        CfgPointKind::Evaluate(value) => neutral_scalar_evaluation(value),
        CfgPointKind::Borrow { place, .. } => &place.binding != formal,
        CfgPointKind::ReborrowThrough { place: ScalarPlace::Dereference { .. }, pointer_point, .. } =>
            resolved_scratch(*pointer_point),
        CfgPointKind::Move { place, owner, ty } => place.projections.is_empty()
            && ((owner == formal && &place.binding == formal) || array_neutral_scalar(ty)
                || (place.binding.declaration_span == scratch.span && matches!(ty, ScalarType::CheckedReference { .. }))),
        CfgPointKind::ReadPlace { pointer_point: Some(pointer), .. } => resolved_scratch(*pointer),
        CfgPointKind::ReadPlace { pointer_point: None, candidates, .. } =>
            matches!(candidates.as_slice(), [place] if &place.binding != formal
                || matches!(place.projections.as_slice(), [ReferencePlaceProjection::Index(_)])),
        CfgPointKind::Assign { target, .. } => {
            if &target.binding == formal {
                if target.projections.is_empty() {
                    flow.array_installs.contains_key(&point.id)
                } else {
                    matches!(target.projections.as_slice(), [ReferencePlaceProjection::Index(_)])
                }
            } else {
                // No scratch slot rebinding, even if the authored lane was
                // already proven disjoint at entry.
                target.binding.declaration_span != scratch.span
            }
        }
        CfgPointKind::Call { output: 0, target: ResolvedCallTarget::Core(
            CoreOperationId::IntExtend | CoreOperationId::IntTrunc | CoreOperationId::SystemPanic
        ), .. } => true,
        CfgPointKind::Call { output, target: ResolvedCallTarget::ModuleCallable {
            source: callee, declaration_span, concrete: ConcreteCallSelection::Declaration,
        }, .. } if callee == source && *declaration_span == declaration => {
            // Only precise declared-safe self recursion may reuse this body
            // effect proof. Secondary lanes borrow the primary occurrence.
            // Same-owner signatures alone do not establish callee effects.
            let primary = if *output == 0 { Some(point.id) } else {
                flow.grouped_array_projections.get(&point.id).copied()
            };
            primary.and_then(|primary| flow.array_calls.get(&primary))
                .is_some_and(|(ordinal, _, owner)|
                    owner == formal && !sites.declared_unsafe_calls.contains(&ordinal.0))
        }
        // No independent scratch-effect summary currently admits an external
        // use here. A typed raw conversion is not such a summary.
        _ => false,
    })
}

fn grouped_scratch_disjoint_actual(body: &Body<'_>, call: CfgPointId, owner: &ReferenceBindingId) -> bool {
    let Some(CfgPointKind::Call { argument_points, .. }) = body.cfg.points.get(call.0).map(|point| &point.kind)
    else { return false };
    let Some(scratch) = argument_points.get(1).and_then(|id| body.cfg.points.get(id.0))
        .and_then(|point| point.possible_origins.as_ref())
    else { return false };
    !scratch.is_empty() && scratch.iter().all(|id| match body.cfg.facts.get(id.0) {
        Some(ReferenceOrigin::Fresh { loan, .. } | ReferenceOrigin::BorrowedFrom { loan, .. }) =>
            loan.mode == ScalarReferenceMutability::Mutable
                && std::iter::successors(Some(loan), |loan| loan.parent.as_deref())
                    .all(|ancestor| &ancestor.origin_place.binding != owner),
        _ => false,
    })
}

// Owning grouped results keep the existing result lanes. The private
// incoming extent is valid only when every normal path returns that same
// owner in lane zero, and every direct user can supply a proven pair.
fn grouped_owning_formal(body: &Body<'_>) -> Option<ByteSpan> {
    let facts = body.facts?;
    let [first, ..] = body.sites.boundary.parameters.as_slice() else { return None };
    let [returned, _, ..] = body.sites.boundary.results.as_slice() else { return None };
    if !body.is_monomorphic || !(facts.array_extent_flow_safe || facts.grouped_scratch_extent)
        || facts.array_invalid || facts.array_returns.is_empty()
        || !same_runtime_array_type(&first.ty, &returned.ty)
        || !matches!(&first.ty, ScalarType::RuntimeArray { element, .. } if **element == ScalarType::U8)
        || !body.sites.boundary.parameters[1 + usize::from(facts.grouped_scratch_extent)..]
            .iter().all(|slot| array_neutral_scalar(&slot.ty))
        || !body.sites.boundary.results[1..].iter().all(|slot| array_neutral_scalar(&slot.ty))
    {
        return None;
    }
    Some(first.span)
}

#[derive(Default)]
struct GroupedRootWindow {
    last_use: Option<CfgPointId>,
    first_effect: Option<CfgPointId>,
}

impl GroupedRootWindow {
    fn read(&mut self, point: CfgPointId) {
        self.last_use = Some(self.last_use.map_or(point, |last| last.max(point)));
    }

    fn invalidate(&mut self, point: CfgPointId) {
        self.first_effect = Some(self.first_effect.map_or(point, |first| first.min(point)));
    }

    fn admits(&self, point: CfgPointId, opaque: Option<CfgPointId>, ordered: bool) -> bool {
        let last_required = self.last_use.map_or(point, |last| last.max(point));
        self.first_effect.into_iter().chain(opaque).all(|effect| ordered && last_required < effect)
    }
}

fn record_grouped_root_effect(
    roots: &mut BTreeMap<ReferenceBindingId, GroupedRootWindow>,
    opaque: &mut Option<CfgPointId>,
    point: &ReferenceFlowPoint,
) {
    let (candidates, whole_only) = match &point.kind {
        CfgPointKind::Release { target: ReleaseTarget::Checked { candidates, .. } }
        | CfgPointKind::Invalidate { candidates, .. } => (Some(candidates.as_slice()), false),
        CfgPointKind::AssignThrough { candidates, .. }
        | CfgPointKind::MoveThrough { candidates, .. }
        | CfgPointKind::DeferredMoveThrough { candidates, .. } => (Some(candidates.as_slice()), true),
        CfgPointKind::Release { target: ReleaseTarget::Raw { .. } } => (Some(&[][..]), false),
        _ => (None, false),
    };
    if let Some(candidates) = candidates {
        if candidates.is_empty() {
            *opaque = Some(opaque.map_or(point.id, |prior| prior.min(point.id)));
        } else {
            for candidate in candidates {
                if whole_only && !candidate.place.projections.is_empty() { continue }
                if let Some(window) = roots.get_mut(&candidate.place.binding) {
                    window.invalidate(point.id);
                }
            }
        }
    }
}

fn private_runtime_exclusive_root_windows(
    cfg: &ScalarReferenceCfg, facts: &CallablePointFacts,
) -> (BTreeMap<ReferenceBindingId, GroupedRootWindow>, Option<CfgPointId>, bool) {
    let guarded: HashSet<_> = cfg.guarded_scalar_allocations().iter().map(|site| &site.binding).collect();
    let mut roots: BTreeMap<_, _> = cfg.allocations.iter().filter(|binding| !guarded.contains(binding))
        .cloned().map(|binding| (binding, GroupedRootWindow::default())).collect();
    let mut opaque = None;
    let mut ordered = true;
    for point in &cfg.points {
        ordered &= point.successors.iter().all(|next| point.id < *next);
        if let CfgPointKind::Invalidate {
            operation: CoreOperationId::Rebind, candidates, ..
        } = &point.kind {
            if candidates.is_empty() {
                return (BTreeMap::new(), None, false);
            }
            for candidate in candidates {
                roots.remove(&candidate.place.binding);
            }
            continue;
        }
        record_grouped_root_effect(&mut roots, &mut opaque, point);
        // Keep the original construction's backing/count pair. Later
        // terminal activity may retire it; whole-value replacements do not
        // use this route and are not recast as the original pair.
        let destroyed = match &point.kind {
            CfgPointKind::Assign { target, .. } if target.projections.is_empty() => Some(&target.binding),
            CfgPointKind::Move { owner, place, .. } | CfgPointKind::DeferredMove { owner, place, .. }
                if place.projections.is_empty() => Some(owner),
            _ => None,
        };
        if let Some(owner) = destroyed {
            roots.remove(owner);
        }
        if let CfgPointKind::AssignThrough { candidates, .. } | CfgPointKind::MoveThrough { candidates, .. }
            | CfgPointKind::DeferredMoveThrough { candidates, .. } = &point.kind
        {
            if candidates.is_empty() {
                return (BTreeMap::new(), None, false);
            }
            for candidate in candidates {
                if candidate.place.projections.is_empty() {
                    roots.remove(&candidate.place.binding);
                }
            }
        }
    }
    for (point, binding) in &facts.raw_address_exposures {
        if let Some(binding) = binding {
            if let Some(window) = roots.get_mut(binding) {
                window.invalidate(*point);
            }
        } else {
            // An unclassified exposure is not evidence of disjointness,
            // regardless of position in the body.
            return (BTreeMap::new(), None, false);
        }
    }
    (roots, opaque, ordered)
}

fn grouped_owner_root_windows(
    body: &Body<'_>, facts: &AggregateFlowResult, plan: &ClosedBody,
) -> (BTreeMap<ReferenceBindingId, GroupedRootWindow>, Option<CfgPointId>, bool) {
    let mut roots: BTreeMap<_, _> = facts.allocation_slots.keys().filter_map(|bind|
        match &body.cfg.initial_points.get(bind.0)?.kind {
            CfgPointKind::Bind { binding } if body.cfg.allocations.contains(binding) =>
                Some((binding.clone(), GroupedRootWindow::default())),
            _ => None,
        }).collect();
    let mut opaque = None;
    let mut ordered = true;
    for point in &body.cfg.points {
        // Claim only simple monotone ordering in the resolved graph. A lower
        // ID is necessarily prior to a higher ID on each reachable path.
        ordered &= point.successors.iter().all(|next| point.id < *next);
        record_grouped_root_effect(&mut roots, &mut opaque, point);
        let mut read = |binding: &ReferenceBindingId| {
            if let Some(window) = roots.get_mut(binding) { window.read(point.id); }
        };
        match &point.kind {
            CfgPointKind::Read { binding } | CfgPointKind::Move { owner: binding, .. }
            | CfgPointKind::DeferredMove { owner: binding, .. } => read(binding),
            CfgPointKind::Borrow { place, .. } => read(&place.binding),
            CfgPointKind::ReadPlace { candidates, .. } => {
                for place in candidates { read(&place.binding); }
            }
            CfgPointKind::Assign { target, .. } => {
                read(&target.binding);
                if target.projections.is_empty() {
                    let same_owner = facts.array_rebinds.get(&point.id)
                        .and_then(|(call, _, destination)| facts.array_calls.get(call)
                            .map(|(ordinal, _, source)| (ordinal, source, destination)))
                        .is_some_and(|(ordinal, source, destination)| source == &target.binding
                            && plan.same_array_rebinds.get(&ordinal.0) == Some(&destination.0));
                    if !same_owner {
                        if let Some(window) = roots.get_mut(&target.binding) { window.invalidate(point.id); }
                    }
                }
            }
            CfgPointKind::AssignThrough { candidates, .. }
            | CfgPointKind::MoveThrough { candidates, .. }
            | CfgPointKind::DeferredMoveThrough { candidates, .. } => {
                for site in candidates { read(&site.place.binding); }
            }
            _ => {}
        }
    }
    (roots, opaque, ordered)
}

fn grouped_owning_extent_calls(
    ordinary: &OrdinaryCohorts,
    bodies: &BTreeMap<BodyKey, Body<'_>>,
    declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    leaves: &BTreeSet<BodyKey>,
    neighbors: &BTreeMap<BodyKey, BTreeSet<BodyKey>>,
    result: &mut ClosedAggregates,
) {
    // Reuse the same grounded return proof used to publish exact grouped
    // same-owner rebinds. Anything else keeps its ordinary existing ABI.
    let mut cohort: BTreeMap<_, _> = bodies.iter().filter_map(|(&key, body)| {
        if key.2.is_some() || !(leaves.contains(&key)
            || neighbors.get(&key).is_some_and(|deps| deps.is_subset(leaves))) {
            return None;
        }
        Some((key, grouped_owning_formal(body)?))
    }).collect();
    if cohort.is_empty() { return }
    let mut calls = BTreeMap::<BodyKey, Vec<(BodyKey, usize, ByteSpan, bool)>>::new();
    let mut roots = HashMap::<BodyKey, _>::new();
    cohort.retain(|key, _| {
        let Some(Some(users)) = ordinary.transport_uses.get(key) else { return false };
        if users.is_empty() { return false }
        let mut sites = Vec::with_capacity(users.len());
        for &(caller, ordinal) in users {
            let Some(body) = bodies.get(&caller) else { return false };
            let Some(facts) = body.facts else { return false };
            let Some(point) = body.cfg.primary_call_point(OccurrenceOrdinal(ordinal)) else { return false };
            let Some((_, _, owner)) = facts.array_calls.get(&point) else { return false };
            if target_body(declarations, body.cfg, point) != Some(*key)
                || !result.bodies.get(&caller).is_some_and(|plan| plan.same_array_rebinds.contains_key(&ordinal)) {
                return false;
            }
            if bodies[key].facts.is_some_and(|facts| facts.grouped_scratch_extent)
                && !grouped_scratch_disjoint_actual(body, point, owner) {
                return false;
            }
            let incoming = body.sites.boundary.parameters.first().is_some_and(|formal|
                formal.span == owner.declaration_span && matches!(formal.ty, ScalarType::RuntimeArray { .. }));
            if !incoming {
                let (windows, opaque, ordered) = roots.entry(caller)
                    .or_insert_with(|| grouped_owner_root_windows(body, facts, &result.bodies[&caller]));
                if !windows.get(owner).is_some_and(|window| window.admits(point, *opaque, *ordered)) {
                    return false;
                }
            }
            sites.push((caller, ordinal, owner.declaration_span, incoming));
        }
        calls.insert(*key, sites);
        true
    });
    let mut dependents = HashMap::<BodyKey, Vec<BodyKey>>::new();
    let mut refused = Vec::new();
    for &key in cohort.keys() {
        let dependencies = calls[&key].iter().filter_map(|(caller, _, _, incoming)|
            incoming.then_some(*caller)).chain(neighbors.get(&key).into_iter().flatten().copied());
        for dependency in dependencies {
            if cohort.contains_key(&dependency) {
                dependents.entry(dependency).or_default().push(key);
            } else {
                refused.push(key);
            }
        }
    }
    while let Some(key) = refused.pop() {
        if cohort.remove(&key).is_some() {
            refused.extend(dependents.remove(&key).into_iter().flatten());
        }
    }
    let mut connected = BTreeMap::<BodyKey, BTreeSet<BodyKey>>::new();
    for key in cohort.keys() {
        for &(caller, _, _, incoming) in &calls[key] {
            if incoming {
                connected.entry(caller).or_default().insert(*key);
                connected.entry(*key).or_default().insert(caller);
            }
        }
    }
    let mut required = BTreeSet::new();
    let mut pending: Vec<_> = cohort.iter().filter_map(|(&key, &formal)| {
        bodies[&key].cfg.initial_points.iter().any(|point| match &point.kind {
            CfgPointKind::ReadPlace { pointer_point: None, candidates, .. } =>
                matches!(candidates.as_slice(), [place] if place.binding.declaration_span == formal
                    && matches!(place.projections.as_slice(), [ReferencePlaceProjection::Index(_)])),
            CfgPointKind::Assign { target, .. } => target.binding.declaration_span == formal
                && matches!(target.projections.as_slice(), [ReferencePlaceProjection::Index(_)]),
            _ => false,
        }).then_some(key)
    }).collect();
    while let Some(key) = pending.pop() {
        if required.insert(key) {
            pending.extend(connected.get(&key).into_iter().flatten().copied());
        }
    }
    for (key, formal) in cohort.into_iter().filter(|(key, _)| required.contains(key)) {
        result.bodies.entry(key).or_default().grouped_owning_extent = Some(formal);
        for &(caller, call, owner, incoming) in &calls[&key] {
            let plan = result.bodies.entry(caller).or_default();
            plan.grouped_owning_extent_calls.insert(call, owner);
            if !incoming { plan.grouped_owning_extent_roots.insert((owner.start, owner.end)); }
        }
    }
}

fn closed_descriptor_routes<Route>(
    ordinary: &OrdinaryCohorts,
    routes: &BTreeMap<BodyKey, Route>,
    can_seal: impl Fn(BodyKey) -> bool,
    forward: impl Fn(BodyKey, &Route) -> Option<(OccurrenceOrdinal, Option<BodyKey>)>,
    caller_target: impl Fn(BodyKey, usize) -> Option<(BodyKey, bool)>,
) -> Vec<BodyKey> {
    // Each wrapper has at most one outgoing edge. A connected component
    // with a terminal descriptor leaf cannot contain a forwarding cycle.
    // Count exact census admissions while walking incoming edges once, so
    // many wrappers sharing one leaf do not rescan that leaf's uses.
    let mut edges = HashMap::new();
    let mut neighbors = HashMap::<_, Vec<_>>::new();
    for (&key, route) in routes {
        if let Some((call, target)) = forward(key, route) {
            if let Some(target) = target.filter(|target| routes.contains_key(target))
            {
                edges.insert(key, (target, call.0));
                neighbors.entry(target).or_default().push(key);
            }
        }
    }
    let mut visited = HashSet::new();
    let mut sealed = Vec::new();
    for &start in routes.keys() {
        if !visited.insert(start) { continue }
        let mut component = Vec::new();
        let mut pending = vec![start];
        let mut grounded = false;
        let mut has_local = false;
        let mut closed = true;
        let mut expected_forwards = 0;
        let mut admitted_forwards = HashSet::new();
        while let Some(key) = pending.pop() {
            component.push(key);
            closed &= can_seal(key);
            match forward(key, &routes[&key]) {
                None => grounded = true,
                Some(_) => {
                    if let Some(&(target, _)) = edges.get(&key) {
                        expected_forwards += 1;
                        if visited.insert(target) { pending.push(target); }
                    } else {
                        closed = false;
                    }
                }
            }
            if let Some(users) = neighbors.get(&key) {
                for &user in users {
                    if visited.insert(user) { pending.push(user); }
                }
            }
            if let Some(uses) = ordinary.transport_uses.get(&key).and_then(Option::as_ref).filter(|uses| !uses.is_empty()) {
                for &(caller, call) in uses {
                    if let Some((_, required)) = caller_target(caller, call).filter(|(target, _)| *target == key) {
                        has_local |= required;
                    } else {
                        if edges.get(&caller) == Some(&(key, call)) {
                            closed &= admitted_forwards.insert(caller);
                        } else {
                            closed = false;
                        }
                    }
                }
            } else {
                closed = false;
            }
        }
        if !(closed && grounded && has_local && admitted_forwards.len() == expected_forwards) { continue }
        sealed.extend(component);
    }
    sealed
}

#[derive(Clone, Copy)]
enum BorrowedExtentRoute {
    Observer(OccurrenceOrdinal, ByteSpan),
    Forward(OccurrenceOrdinal, CfgPointId),
}

#[derive(Clone, Copy)]
enum BorrowedExtentSource {
    Allocation(Option<ByteSpan>),
    WidenedCurrent,
}

fn seal_borrowed_extent_observers(
    ordinary: &OrdinaryCohorts,
    observations: &BTreeMap<BodyKey, BorrowedExtentRoute>,
    callers: &[(BodyKey, &Body<'_>, CfgPointId, OccurrenceOrdinal, ByteSpan, BorrowedExtentSource)],
    declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    bodies: &BTreeMap<BodyKey, Body<'_>>,
    result: &mut ClosedAggregates,
    checked_access: bool,
) {
    if !checked_access || observations.is_empty() { return; }
    let mut sites = HashMap::new();
    for &(caller, body, point, occurrence, declaration, source) in callers {
        if let Some(target) = target_body(declarations, body.cfg, point).filter(|target| observations.contains_key(target)) {
            sites.insert((caller, occurrence.0), (target, declaration, source));
        }
    }
    if sites.is_empty() { return; }
    let sealed = closed_descriptor_routes(ordinary, observations, |key| !result.bodies.contains_key(&key), |key, route| match *route {
        BorrowedExtentRoute::Observer(..) => None,
        BorrowedExtentRoute::Forward(call, point) => Some((call, target_body(declarations, bodies[&key].cfg, point))),
    }, |caller, call| sites.get(&(caller, call)).map(|(target, ..)| (*target, true)));
    for target in sealed {
        let definition = result.bodies.entry(target).or_default();
        match observations[&target] {
            BorrowedExtentRoute::Observer(observation, formal) =>
                definition.borrowed_extent_observer = Some((observation.0, formal)),
            BorrowedExtentRoute::Forward(call, _) =>
                definition.borrowed_extent_forward = Some(call.0),
        }
        for &(caller, call) in ordinary.transport_uses[&target].as_ref().expect("complete borrowed extent census") {
            if let Some(&(_, owner, source)) = sites.get(&(caller, call)) {
                let plan = result.bodies.entry(caller).or_default();
                match source {
                    BorrowedExtentSource::Allocation(alias) => plan.borrowed_extent_call = Some((call, owner, alias)),
                    BorrowedExtentSource::WidenedCurrent => {
                        plan.borrowed_current_widened_extents.insert(call, owner);
                    }
                }
            }
        }
    }
}

fn exact_borrowed_extent_forward(body: &Body<'_>, point: CfgPointId, call: OccurrenceOrdinal) -> bool {
    let [formal] = body.sites.boundary.parameters.as_slice() else { return false };
    let points = &body.cfg.initial_points;
    let Some(signature) = body.sites.checked_call_signatures.get(&call) else { return false };
    let [ty] = signature.parameters.as_slice() else { return false };
    if !body.is_monomorphic || body.sites.declared_unsafe_calls.contains(&call.0)
        || !matches!((&formal.ty, ty), (
            ScalarType::CheckedReference { mutability: ScalarReferenceMutability::Shared, inner: source },
            ScalarType::CheckedReference { mutability: ScalarReferenceMutability::Shared, inner: destination },
        ) if same_runtime_array_type(source, destination))
        || !matches!(signature.outputs.outputs.as_slice(), [output] if output.ty == ScalarType::U64)
    {
        return false;
    }
    let Some(ReferenceFlowPoint { kind: CfgPointKind::Call { output: 0, target: ResolvedCallTarget::ModuleCallable {
        concrete: ConcreteCallSelection::Declaration, ..
    }, argument_points, .. }, successors, .. }) = points.get(point.0) else { return false };
    let ([read], [output]) = (argument_points.as_slice(), successors.as_slice()) else { return false };
    let CfgPointKind::Read { binding } = &points[read.0].kind else { return false };
    binding.declaration_span == formal.span && points[read.0].successors.as_slice() == [point]
        && matches!(points[output.0].kind, CfgPointKind::ReturnOutput { output: 0, value_point, checked: false } if value_point == point)
        && points.iter().all(|current| match &current.kind {
            CfgPointKind::Entry | CfgPointKind::ScopeEnter | CfgPointKind::ScopeExit | CfgPointKind::Return => true,
            CfgPointKind::Bind { binding: actual } => actual == binding
                && points[0].successors.as_slice() == [current.id] && current.scope == ReferenceScopeId(0),
            _ => [*read, point, *output].contains(&current.id),
        })
}

fn exact_borrowed_extent_observer(body: &Body<'_>, point: CfgPointId, call: OccurrenceOrdinal) -> bool {
    let [formal] = body.sites.boundary.parameters.as_slice() else { return false };
    body.is_monomorphic
        && !body.sites.declared_unsafe_calls.contains(&call.0)
        && (|| {
            let points = &body.cfg.initial_points;
            let CfgPointKind::Call { output: 0, target: ResolvedCallTarget::Core(CoreOperationId::ArrayLen),
                argument_points, .. } = &points[point.0].kind else { return false };
            let [borrow] = argument_points.as_slice() else { return false };
            let [output] = points[point.0].successors.as_slice() else { return false };
            let CfgPointKind::Borrow { place, loan } = &points[borrow.0].kind else { return false };
            (loan.mode == ScalarReferenceMutability::Shared && loan.parent.is_some()
                && place.binding.declaration_span == formal.span
                && points[borrow.0].successors.as_slice() == [point]
                && matches!(points[output.0].kind, CfgPointKind::ReturnOutput { output: 0, value_point, checked: false }
                    if value_point == point))
                && points.iter().all(|current| match &current.kind {
                    CfgPointKind::Entry | CfgPointKind::ScopeEnter | CfgPointKind::ScopeExit | CfgPointKind::Return => true,
                    CfgPointKind::Read { binding } => binding == &place.binding,
                    CfgPointKind::Bind { binding } => binding == &place.binding
                        && points[0].successors.as_slice() == [current.id]
                        && current.scope == ReferenceScopeId(0),
                    _ => [*borrow, point, *output].contains(&current.id),
                })
        })()
}

fn install_literal_array_plans(
    callers: &[(BodyKey, &Body<'_>, &LiteralArrayRoute)],
    bodies: &BTreeMap<BodyKey, Body<'_>>,
    declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    result: &mut ClosedAggregates,
) {
    let resolve = |callee: BodyKey| {
        let leaf = bodies.get(&callee)?;
        if !leaf.is_monomorphic || callee.2.is_some() {
            return None;
        }
        let LiteralArrayRoute::FreshLeaf { allocation, output } =
            leaf.facts?.proved_literal_array_route()? else { return None };
        let [returned] = leaf.sites.boundary.results.as_slice() else { return None };
        Some((allocation, output, &returned.ty, leaf.sites.boundary.parameters.as_slice()))
    };
    let mut distinct = Vec::new();
    for &(caller, body, route) in callers {
        let LiteralArrayRoute::Replacement { original, write, exit, block, unit } = *route else { continue };
        let Some(callee) = target_body(declarations, body.cfg, write.rhs) else { continue };
        let Some((fresh, final_output, returned, formals)) = resolve(callee) else { continue };
        let Some(signature) = body.sites.checked_call_signatures.get(&write.producer) else { continue };
        let [output] = signature.outputs.outputs.as_slice() else { continue };
        if !same_runtime_array_type(&output.ty, returned) {
            continue;
        }
        let mut pair = LiteralArrayPair {
            caller, callee, established_alternate: None, original, fresh, final_output, write, exit, block, unit,
        };
        let parameters = LiteralArrayParameters {
            caller: &body.sites.boundary.parameters, callee: formals, signature: &signature.parameters,
        };
        if let Some(other) = unit.and_then(|unit| unit.other_write) {
            let Some(other_signature) = body.sites.checked_call_signatures.get(&other.producer) else { continue };
            let [other_output] = other_signature.outputs.outputs.as_slice() else { continue };
            if other_signature.parameters != signature.parameters
                || !same_runtime_array_type(&other_output.ty, &output.ty)
            {
                continue;
            }
            let Some(other_callee) = target_body(declarations, body.cfg, other.rhs) else { continue };
            if other_callee != callee {
                let Some((allocation, output, other_returned, other_formals)) =
                    resolve(other_callee) else { continue };
                if !same_runtime_array_type(&other_output.ty, other_returned)
                    || !other_formals.iter().map(|slot| (slot.ordinal, &slot.ty))
                        .eq(formals.iter().map(|slot| (slot.ordinal, &slot.ty)))
                    || !matches!(fresh.extent, FreshArrayExtent::Literal(_))
                    || !matches!(allocation.extent, FreshArrayExtent::Literal(_))
                {
                    continue;
                }
                pair.established_alternate = Some((other_callee, allocation, output));
                distinct.push((pair, parameters));
                continue;
            }
        }
        enroll_literal_array_pair(result, pair, parameters);
    }
    // Existing candidates have first claim; distinct routes may reuse only
    // their exact established producer plans and never write producer plans.
    for (pair, parameters) in distinct {
        enroll_literal_array_pair(result, pair, parameters);
    }
}

fn recommit_extent_occurrence(
    body: &Body<'_>, point: CfgPointId, ordinal: OccurrenceOrdinal, position: usize,
) -> Option<OccurrenceOrdinal> {
    let call = body.cfg.initial_points.get(point.0)?;
    let CfgPointKind::Call { output: 0, argument_points, .. } = &call.kind else { return None };
    if call.id != point || call.source_span.source != *body.source
        || call.source_span.range != body.sites.occurrences.get(ordinal.0)?.span
        || body.facts?.array_calls.get(&point).map(|(call, _, _)| *call) != Some(ordinal)
    {
        return None;
    }
    let OccurrenceNode::Expression(argument) = *body.sites.structure.edges.get(&(
        OccurrenceParent::Expression(ordinal), OccurrenceEdge::CallArgument(position),
    ))? else { return None };
    (body.sites.structure.checked_types.expressions.get(&argument) == Some(&ScalarType::U64)
        && argument_points.get(position).is_some()).then_some(argument)
}

fn formal_recommit_extent(
    body: &Body<'_>, point: CfgPointId, ordinal: OccurrenceOrdinal, extent: RecommittedArrayExtent,
) -> Option<RecommittedArrayExtent> {
    let RecommittedArrayExtent::Formal(position) = extent else { return Some(extent) };
    let argument = recommit_extent_occurrence(body, point, ordinal, position)?;
    let PlainNameIdentity::Lexical(identity) = body.sites.prepared_plain_name(argument)? else { return None };
    let CfgPointKind::Call { argument_points, .. } = &body.cfg.initial_points.get(point.0)?.kind
    else { return None };
    let read = body.cfg.initial_points.get(argument_points[position].0)?;
    let CfgPointKind::Read { binding } = &read.kind else { return None };
    if read.source_span.source != *body.source
        || read.source_span.range != body.sites.occurrences.get(argument.0)?.span
    {
        return None;
    }
    let formal = body.sites.boundary.parameters.iter().find(|slot| slot.span == identity.declaration_span)?;
    (binding == identity && identity.source == *body.source && formal.ty == ScalarType::U64
        && identity.function_span == body.cfg.initial_points.first()?.source_span.range)
        .then_some(RecommittedArrayExtent::Formal(formal.ordinal))
}

fn fresh_recursive_recommit(
    body: &Body<'_>, key: BodyKey, bodies: &BTreeMap<BodyKey, Body<'_>>,
    declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
) -> Option<RecommittedArrayExtent> {
    let facts = body.facts?;
    if !body.is_monomorphic || !facts.array_neutral || facts.array_invalid
        || facts.array_conditional_forwarded
    {
        return None;
    }
    let mut ground = None;
    let mut recursive = None;
    for path in &facts.array_returns {
        let path = path.as_ref()?;
        let point = path.last_producer?;
        if path.tail_call.is_some() || path.dependencies.len() != 1 || !path.dependencies.contains(&point) {
            return None;
        }
        let (ordinal, _, _) = facts.array_calls.get(&point)?;
        let target = target_body(declarations, body.cfg, point)?;
        if target == key {
            // The ordinary branch-only forwarding slice has one exact self call.
            if recursive.replace((point, *ordinal)).is_some() {
                return None;
            }
        } else {
            let leaf = bodies.get(&target)?;
            if !leaf.is_monomorphic || leaf.source != body.source {
                return None;
            }
            let extent = formal_recommit_extent(body, point, *ordinal, leaf.facts?.fresh_recommit_leaf?)?;
            if ground.replace(extent).is_some_and(|prior| prior != extent) {
                return None;
            }
        }
    }
    let extent = ground?;
    if facts.array_rebinds.len() != facts.array_returns.len() || facts.array_calls.len() != facts.array_returns.len()
        || body.cfg.initial_points.iter().any(|point| match &point.kind {
            CfgPointKind::ReadPlace { .. } => true,
            CfgPointKind::Assign { target, .. } => match extent {
                RecommittedArrayExtent::Literal(_) => false,
                RecommittedArrayExtent::Formal(slot) => body.sites.boundary.parameters.get(slot)
                    .is_none_or(|formal| target.binding.declaration_span == formal.span),
            },
            _ => false,
        })
    {
        return None;
    }
    let (point, ordinal) = recursive?;
    (formal_recommit_extent(body, point, ordinal, extent)? == extent).then_some(extent)
}

#[derive(Eq, Hash, PartialEq)]
struct FreshRecursiveCallSignature(Vec<ScalarTypeIdentity>, Vec<ScalarTypeIdentity>);

fn fresh_recursive_call_signature<'a>(
    parameters: impl Iterator<Item = &'a ScalarType>, outputs: impl Iterator<Item = &'a ScalarType>,
) -> FreshRecursiveCallSignature {
    FreshRecursiveCallSignature(parameters.map(scalar_type_identity).collect(), outputs.map(scalar_type_identity).collect())
}

fn could_call_fresh_recursive_array(
    signature: Option<&CheckedCallSignature>, candidates: &HashSet<FreshRecursiveCallSignature>,
) -> bool {
    signature.is_none_or(|sig| neutral_array_signature(&sig.parameters, &sig.outputs)
        && candidates.contains(&fresh_recursive_call_signature(
            sig.parameters.iter(), sig.outputs.outputs.iter().map(|output| &output.ty),
        )))
}

fn install_fresh_recursive_recommits<'a>(
    reservations: &AggregateReservations, module_at: &impl Fn(usize) -> Option<ModuleInput<'a>>,
    bodies: &BTreeMap<BodyKey, Body<'_>>, declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    result: &mut ClosedAggregates,
) -> Result<(), String> {
    let mut returns = BTreeMap::new();
    for (&key, body) in bodies {
        if let Some(extent) = fresh_recursive_recommit(body, key, bodies, declarations) {
            returns.insert(key, extent);
        }
    }
    if returns.is_empty() { return Ok(()) }
    let signatures: HashSet<_> = returns.keys().map(|key| {
        let boundary = &bodies[key].sites.boundary;
        fresh_recursive_call_signature(boundary.parameters.iter().map(|slot| &slot.ty),
            boundary.results.iter().map(|slot| &slot.ty))
    }).collect();
    let mut planned = Vec::new();
    for (&key, body) in bodies {
        let Some(facts) = body.facts.filter(|_| body.is_monomorphic) else { continue };
        if facts.array_rebinds.is_empty() { continue }
        let forward = returns.contains_key(&key);
        let local = (!forward).then(|| facts.allocation_slots.keys().filter_map(|bind| {
            match &body.cfg.initial_points.get(bind.0)?.kind {
                CfgPointKind::Bind { binding } => Some(binding),
                _ => None,
            }
        }).collect::<HashSet<_>>());
        for (&assign, &(call, ref binding, destination)) in &facts.array_rebinds {
            let Some(target) = target_body(declarations, body.cfg, call) else { continue };
            let Some(callee) = bodies.get(&target).filter(|callee| callee.source == body.source) else { continue };
            let extent = if forward {
                returns.get(&target).copied().or_else(|| callee.facts?.fresh_recommit_leaf)
            } else {
                if body.cfg.initial_points[assign.0].scope != ReferenceScopeId(0)
                    || !local.as_ref().is_some_and(|owners| owners.contains(binding))
                {
                    continue;
                }
                returns.get(&target).copied()
            };
            let Some(size) = extent else { continue };
            let Some(&(ordinal, _, _)) = facts.array_calls.get(&call) else { continue };
            let argument = match size {
                RecommittedArrayExtent::Literal(_) => None,
                RecommittedArrayExtent::Formal(position) => {
                    let Some(occurrence) = recommit_extent_occurrence(body, call, ordinal, position) else { continue };
                    Some(occurrence.0)
                }
            };
            planned.push((key, target, ordinal, ClosedFreshRecommit {
                destination: destination.0, size, argument, forward,
            }));
        }
    }
    let covered: HashSet<_> = planned.iter().map(|&(caller, target, ordinal, _)| (caller, target, ordinal)).collect();
    let mut definitions = HashMap::<&SourceIdentity, HashMap<ByteSpan, BodyKey>>::new();
    for &key @ (module, item, _) in returns.keys() {
        let input = module_at(module).ok_or("missing fresh array result module")?;
        let Some(ScalarItem::Function(function)) = input.items.get(item) else {
            return Err("missing fresh array result declaration".into());
        };
        definitions.entry(input.source).or_default().insert(function.name_span, key);
    }
    let declaration_key = |source: &SourceIdentity, span: ByteSpan| {
        definitions.get(source).and_then(|functions| functions.get(&span)).copied()
    };
    let mut rejected = BTreeSet::new();
    for &caller @ (module, item, arm) in reservations.bodies.keys() {
        let input = module_at(module).ok_or("missing fresh return use module")?;
        let sites = input.calls.function_body(item, arm).ok_or("missing fresh return use body")?;
        if !matches!(&sites.plain_names, PlainNameFacts::Prepared(_))
            || sites.allocation_length_calls.iter().any(|ordinal| !sites.allocation_length_call_targets.contains_key(ordinal))
        {
            return Err(format!("cannot verify fresh array return without prepared ownership uses in {:?}", input.source));
        }
        for escape in &sites.callable_escapes {
            if let Some(key) = declaration_key(&escape.source, escape.range) {
                rejected.insert(key);
            }
        }
        let direct_result = |target: &ResolvedCallTarget, ordinal: Option<OccurrenceOrdinal>| {
            match target {
                ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete } => {
                    declaration_key(source, *declaration_span)
                        .filter(|key| !matches!(concrete, ConcreteCallSelection::Declaration)
                            || !ordinal.is_some_and(|ordinal| covered.contains(&(caller, *key, ordinal))))
                }
                _ => None,
            }
        };
        for (&ordinal, target) in &sites.allocation_length_call_targets {
            if could_call_fresh_recursive_array(sites.checked_call_signatures.get(&ordinal), &signatures)
                && matches!(target, ResolvedCallTarget::LocalCallable(_) | ResolvedCallTarget::CallableField { .. })
            {
                return Err(format!("cannot verify indirect fresh array use in {:?}", input.source));
            }
            if let Some(key) = direct_result(target, None) {
                rejected.insert(key);
            }
        }
        for call in &sites.call_occurrences {
            let target = &sites.sites.get(call.site).ok_or("missing fresh return call occurrence")?.target;
            if matches!(target, ResolvedCallTarget::LocalCallable(_) | ResolvedCallTarget::CallableField { .. })
                && could_call_fresh_recursive_array(sites.checked_call_signatures.get(&call.ordinal), &signatures)
            {
                return Err(format!("cannot verify indirect fresh array use in {:?}", input.source));
            }
            if let Some(key) = direct_result(target, Some(call.ordinal)) {
                rejected.insert(key);
            }
        }
    }
    for &module in &reservations.modules {
        let input = module_at(module).ok_or("missing fresh return use module")?;
        let ModuleInitializationDetail::Occurrences(topology) = &input.calls.initialization.detail else {
            return Err("missing fresh return initializer use inventory".into());
        };
        for escape in &topology.callable_escapes {
            if let Some(key) = declaration_key(&escape.source, escape.range) {
                rejected.insert(key);
            }
        }
        for &ordinal in &topology.calls {
            match input.calls.initialization.call_target(ordinal) {
                Some(ModuleInitializationCallTarget::Direct { declaration, .. }
                    | ModuleInitializationCallTarget::Generic { declaration, .. }) => {
                    if let Some(key) = declaration_key(&declaration.source, declaration.range) {
                        rejected.insert(key);
                    }
                }
                Some(ModuleInitializationCallTarget::CallableBinding(_) | ModuleInitializationCallTarget::CallableField { .. })
                    if could_call_fresh_recursive_array(topology.checked_call_signatures.get(&ordinal), &signatures) =>
                        return Err(format!("cannot verify indirect fresh array initializer use in {:?}", input.source)),
                None => return Err(format!("missing fresh array initializer call target in {:?}", input.source)),
                _ => {}
            }
        }
    }
    if let Some(key) = rejected.first() {
        return Err(format!("fresh recursive array result has an unsupported ownership receiver in {:?}", bodies[key].source));
    }
    for (key, target, ordinal, receipt) in planned {
        let plan = result.bodies.entry(key).or_default();
        let has_literal_replacement = matches!(plan.literal_array,
            Some(ClosedLiteralArray::Replacement { call, unit, .. })
                if call == ordinal.0 || unit.and_then(|unit| unit.other_writer)
                    .is_some_and(|writer| writer.call == ordinal.0));
        if plan.same_array_rebinds.contains_key(&ordinal.0) || has_literal_replacement {
            return Err(format!("overlapping array ownership receipts at {key:?} for {target:?}"));
        }
        plan.fresh_array_recommits.insert(ordinal.0, receipt);
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct SelectedReturnDependency {
    target: BodyKey,
    primary: bool,
    recursive_allowed: bool,
}

// Only exact selected-return bodies enter this condensed graph. Both walks
// are iterative; each indexed edge is visited a fixed number of times.
fn selected_return_components(
    graph: &[(BodyKey, Vec<SelectedReturnDependency>)],
) -> Vec<(Vec<BodyKey>, Vec<BodyKey>)> {
    let count = graph.len();
    // Assign selected body IDs in the existing declaration order, then
    // assign external target IDs on first occurrence. The index is queried
    // only while building adjacency; hash iteration does not set ordering.
    let mut keys: Vec<_> = graph.iter().map(|(key, _)| *key).collect();
    let mut index: HashMap<_, _> = keys.iter().copied().enumerate().map(|(id, key)| (key, id)).collect();
    let mut reverse = vec![Vec::new(); count];
    let edges: Vec<Vec<_>> = graph.iter().enumerate().map(|(caller, (_, edges))| edges.iter().map(|edge| {
        let target = *index.entry(edge.target).or_insert_with(|| {
            let id = keys.len();
            keys.push(edge.target);
            id
        });
        if target < count {
            reverse[target].push(caller);
        }
        (target, edge.primary, edge.recursive_allowed)
    }).collect()).collect();

    let mut ordered = Vec::with_capacity(count);
    let mut visited = vec![false; count];
    let mut stack = Vec::new();
    for start in 0..count {
        if visited[start] { continue; }
        stack.push((start, false));
        while let Some((node, done)) = stack.pop() {
            if done {
                ordered.push(node);
            } else if !std::mem::replace(&mut visited[node], true) {
                stack.push((node, true));
                stack.extend(edges[node].iter().filter(|(target, _, _)| *target < count)
                    .map(|&(target, _, _)| (target, false)));
            }
        }
    }

    let unassigned = usize::MAX;
    let mut group = vec![unassigned; count];
    let mut dependency_seen = vec![unassigned; keys.len()];
    let mut stamp = 0;
    let mut pending = Vec::new();
    let mut members = Vec::new();
    let mut result = Vec::new();
    while let Some(start) = ordered.pop() {
        if group[start] != unassigned { continue; }
        group[start] = stamp;
        pending.push(start);
        members.clear();
        while let Some(node) = pending.pop() {
            members.push(node);
            for &caller in &reverse[node] {
                if group[caller] == unassigned {
                    group[caller] = stamp;
                    pending.push(caller);
                }
            }
        }

        let mut external = Vec::new();
        let mut external_primary = false;
        let mut valid = true;
        for &member in &members {
            let mut self_edges = 0;
            for &(target, primary, recursive_allowed) in &edges[member] {
                if target < count && group[target] == stamp {
                    self_edges += usize::from(target == member);
                    if !recursive_allowed || !primary || self_edges > 1 {
                        valid = false;
                    }
                } else {
                    external_primary |= primary;
                    if dependency_seen[target] != stamp {
                        dependency_seen[target] = stamp;
                        external.push(keys[target]);
                    }
                }
            }
        }
        // An SCC cannot seed itself. In particular, an independently
        // released sibling never supplies the result that roots recurrence.
        if valid && external_primary {
            result.push((members.iter().map(|&id| keys[id]).collect(), external));
        }
        stamp += 1;
    }
    result
}

// A bounded literal access only needs its own byte offset to be
// representable. Never restrict a shared producer's allocation size for it.
fn returned_array_index_fits_offset(index: u64, ty: &ScalarType, target: ScalarTargetLayout) -> bool {
    if !ordinary_value(ty) {
        return false;
    }
    let Ok(layout) = crate::scalar::layout_for_type(ty, target) else { return false };
    let maximum = match target.pointer_size {
        4 => i32::MAX as u64,
        8 => i64::MAX as u64,
        _ => return false,
    };
    index.checked_mul(layout.size).is_some_and(|offset| offset <= maximum)
}

/// Borrow only call-reachable CFGs and compute each result once. A gray
/// dependency is a cycle, not evidence of an allocation-free value.
fn allocation_free_integer_graph(
    root: BodyKey,
    memo: &mut HashMap<BodyKey, bool>,
    mut dependencies: impl FnMut(BodyKey) -> Option<Vec<BodyKey>>,
) -> bool {
    if let Some(&known) = memo.get(&root) { return known; }
    let mut in_progress = HashMap::<BodyKey, Vec<BodyKey>>::new();
    let mut stack = vec![(root, false)];
    while let Some((key, exit)) = stack.pop() {
        if memo.contains_key(&key) { continue; }
        if exit {
            let children = in_progress.remove(&key).expect("entered scalar initializer callable");
            memo.insert(key, children.into_iter().all(|child| memo.get(&child) == Some(&true)));
        } else if in_progress.contains_key(&key) {
            // No partially validated body can authorize a call.
            memo.insert(key, false);
            in_progress.remove(&key);
        } else if let Some(children) = dependencies(key) {
            stack.push((key, true));
            stack.extend(children.iter().rev().map(|&child| (child, false)));
            in_progress.insert(key, children);
        } else {
            memo.insert(key, false);
        }
    }
    memo.get(&root) == Some(&true)
}

fn closed_aggregates<'a>(
    reservations: &AggregateReservations,
    module_at: impl Fn(usize) -> Option<ModuleInput<'a>>,
    result_at: impl Fn(BodyKey, &'a ScalarFunction) -> Option<(Option<&'a AggregateFlowResult>, &'a ScalarReferenceCfg)>,
    initializers: impl Iterator<Item = &'a ModuleInitializationRegion> + Clone,
    projected_returns: &BTreeMap<BodyKey, crate::scalar::control::ClosedProjectedOwner>,
    projected_checked_returns: &BTreeMap<BodyKey, crate::scalar::control::ClosedProjectedOwner>,
    composed_indexed: &BTreeMap<BodyKey, crate::scalar::control::ClosedProjectedOwner>,
    checked_relay_leaves: impl Fn(BodyKey, &Body<'a>, ScalarReferenceMutability) -> Option<BTreeSet<usize>>,
) -> Result<ClosedAggregates, String> {
    let mut ordinary = OrdinaryCohorts::default();
    let mut bodies = BTreeMap::new();
    let mut fixed_view_bodies = BTreeMap::new();
    let mut declarations = HashMap::new();
    let mut storage_uses = HashMap::<&SourceSpan, usize>::new();
    let mut array_descriptor_identities = BTreeMap::new();
    let mut borrowed_extent_observers = BTreeMap::new();
    let mut fallible_call_requests = Vec::new();
    let mut guarded_array_requests = Vec::new();
    let mut ordinary_array_requests = Vec::new();
    let mut guarded_array_choices = Vec::new();
    let mut fallible_expressions = Vec::new();
    let mut ordinary_expressions = Vec::new();
    let mut ordinary_fallible_candidates = BTreeSet::new();
    for (&key @ (module, item, arm), &is_monomorphic) in &reservations.bodies {
        let input = module_at(module).ok_or_else(|| format!("missing emitted aggregate module {module}"))?;
        let Some(ScalarItem::Function(function)) = input.items.get(item) else {
            return Err(format!("missing emitted aggregate declaration {key:?}"));
        };
        let body = arm.map_or(Some(function), |i| function.overload_arms.get(i))
            .ok_or_else(|| format!("missing emitted aggregate callable instance {key:?}"))?;
        let sites = input.calls.function_body(item, arm)
            .ok_or_else(|| format!("missing emitted aggregate call scope {key:?}"))?;
        let (facts, cfg) = result_at(key, body)
            .ok_or_else(|| format!("missing emitted aggregate result {key:?}"))?;
        declarations.insert((input.source, function.name_span), (module, item));
        if let Some(facts) = facts {
            if !facts.guarded_array_returns.is_empty() && (!is_monomorphic || arm.is_some()) {
                return Err("guarded owned array call requires an exact monomorphic caller".into());
            }
            for (root, paths) in &facts.guarded_array_returns {
                guarded_array_requests.extend(paths.iter().map(|&(point, ordinal)| (key, cfg, point, ordinal)));
                if matches!(paths.as_slice(), [_, _, ..]) {
                    guarded_array_choices.push((key, *root, paths.as_slice()));
                }
            }
            fallible_call_requests.extend(facts.fallible_call_initializers.iter()
                .map(|&(call, ordinal)| (key, input.source, cfg, call, ordinal, None)));
            if is_monomorphic && arm.is_none() {
                for (call, receiver, paths) in &facts.ordinary_array_receivers {
                    let demanded = matches!(receiver, OrdinaryArrayDestination::Replace { .. })
                        || facts.ordinary_array_extent_demands.contains(call);
                    let projected_index = facts.ordinary_array_index_demands.contains(call);
                    if facts.ordinary_array_incompatible_uses.contains(call) {
                        if demanded { return Err("ordinary returned array extent requires one non-escaping lexical backing".into()); }
                        continue;
                    }
                    ordinary_array_requests.push((key, cfg, *call, *receiver, paths.as_slice(), demanded, projected_index));
                }
                ordinary_fallible_candidates.extend(facts.ordinary_fallible_call_candidates.iter()
                    .map(|ordinal| (key, ordinal.0)));
                ordinary_expressions.extend(facts.ordinary_fallible_expressions.iter().map(|proof| (key, cfg, proof)));
            }
            for operation in &facts.fallible_call_expressions {
                fallible_call_requests.extend(operation.calls.iter().map(|&(call, ordinal)|
                    (key, input.source, cfg, call, ordinal, Some(operation.expression))));
                fallible_expressions.push((key, operation));
            }

        }
        if is_monomorphic && arm.is_none() && facts.is_some_and(|facts|
            matches!(facts.proved_literal_array_route(), Some(LiteralArrayRoute::FreshLeaf { .. })))
        {
            ordinary.transport_uses.entry(key).or_insert_with(|| Some(Vec::new()));
        }
        ordinary.seed(
            key, is_monomorphic, input.source, function, input.structs, sites, reservations.snapshot_struct,
        );
        for (storage, uses) in &sites.structure.module_storage_uses {
            *storage_uses.entry(storage).or_default() += uses.len();
        }
        // This path proves ordinary record/backing transport, not an
        // owning-reference flow. It must see its prepared producer, selected
        // wrapper and lexical sink even when there is no legacy observation.
        let fixed_view_candidate = match (arm, body.body.items.as_slice()) {
            (None, [ScalarBlockItem::LocalBinding(_), .., ScalarBlockItem::Expression(ScalarExpression::StructLiteral { .. })])
            | (Some(_), [ScalarBlockItem::Expression(ScalarExpression::Call { .. })]) => true,
            (None, items) => items.len().checked_sub(body.body.final_output_values.len())
                .and_then(|first_output| items.split_at_checked(first_output))
                .is_some_and(|(bindings, outputs)| {
                    !bindings.is_empty() && bindings.iter().all(|item| matches!(item,
                        ScalarBlockItem::LocalBinding(row) if matches!(row.receivers.as_slice(), [receiver]
                            if matches!(receiver.ty, ScalarType::Struct(_)))
                            && matches!(row.value, ScalarExpression::Call { .. })))
                        && outputs.iter().any(|item| matches!(item, ScalarBlockItem::Expression(ScalarExpression::Block(_))))
                        && outputs.iter().all(|item| matches!(item,
                            ScalarBlockItem::Expression(ScalarExpression::Block(_) | ScalarExpression::Member { .. })))
                }),
            _ => false,
        };
        if is_monomorphic && fixed_view_candidate {
            fixed_view_bodies.insert(key, Body {
                facts, cfg, sites, source: input.source, is_monomorphic, supports_input_result: false,
            });
        }
        if facts.is_some_and(AggregateFlowResult::has_observations)
            || !sites.callable_escapes.is_empty() {
            let supports_input_result = matches!(&body.signature, ScalarType::Callable { outputs, .. }
                if match outputs.outputs.as_slice() {
                    [] => true,
                    [output] => output.ty == ScalarType::Unit || ordinary_value(&output.ty)
                        || (checked_scalar_output(&sites.boundary.root_outputs)
                            && facts.is_some_and(|facts| facts.independent_checked_result || facts.checked_successor_result)),
                    [left, right] => ordinary_value(&left.ty) && ordinary_value(&right.ty),
                    _ => false,
                });
            let body = Body { facts, cfg, sites, source: input.source, is_monomorphic, supports_input_result };
            if arm.is_none() {
                if let Some((_, observation, formal)) = facts.and_then(|facts| facts.borrowed_extent_observer)
                    .filter(|(point, call, _)| exact_borrowed_extent_observer(&body, *point, *call))
                {
                    borrowed_extent_observers.insert(key, BorrowedExtentRoute::Observer(observation, formal));
                    ordinary.transport_uses.entry(key).or_insert_with(|| Some(Vec::new()));
                } else if let Some((point, call)) = facts.and_then(|facts| facts.borrowed_extent_forward)
                    .filter(|(point, call)| exact_borrowed_extent_forward(&body, *point, *call))
                {
                    borrowed_extent_observers.insert(key, BorrowedExtentRoute::Forward(call, point));
                    ordinary.transport_uses.entry(key).or_insert_with(|| Some(Vec::new()));
                }
                if grouped_owning_formal(&body).is_some() {
                    ordinary.transport_uses.entry(key).or_insert_with(|| Some(Vec::new()));
                }
                if let Some(route) = array_descriptor_route(&body) {
                    array_descriptor_identities.insert(key, route);
                    ordinary.transport_uses.entry(key).or_insert_with(|| Some(Vec::new()));
                }
            }
            bodies.insert(key, body);
        }
    }
    let multi_producers: BTreeMap<_, _> = bodies.iter().filter_map(|(&key, body)| {
        if !body.is_monomorphic || key.2.is_some() { return None; }
        Some((key, body.facts?.sealed_multi_result.as_ref()?))
    }).collect();
    let multi_forwarders: BTreeMap<_, _> = bodies.iter().filter_map(|(&key, body)| {
        if !body.is_monomorphic || key.2.is_some() { return None; }
        let (call, lanes) = body.facts?.sealed_multi_forward.as_ref()?;
        let target = target_body(&declarations, body.cfg, *call)?;
        (multi_producers.get(&target)?.len() == lanes.len()).then_some((key, (*call, lanes)))
    }).collect();
    let mut identity_relays = BTreeMap::<BodyKey, usize>::new();
    let mut identity_waiters = BTreeMap::<(BodyKey, usize), Vec<(BodyKey, usize)>>::new();
    let mut identity_pending = Vec::new();
    for (&key, body) in &bodies {
        if key.2.is_some() { continue; }
        if let Some(slot) = body.exact_identity_relay_slot() {
            identity_pending.push((key, slot));
        } else if let Some((slot, point, target_slot)) = body.exact_identity_relay_dependency() {
            if let Some(target) = target_body(&declarations, body.cfg, point) {
                identity_waiters.entry((target, target_slot)).or_default().push((key, slot));
            }
        }
    }
    // Pure tail wrappers inherit the unchanged-formal promise only from a
    // grounded leaf with the exact addressed formal slot. A cycle is not a
    // proof, and a sealed pure chain uses the existing identity transport.
    while let Some((key, slot)) = identity_pending.pop() {
        if identity_relays.insert(key, slot).is_none() {
            if let Some(waiters) = identity_waiters.remove(&(key, slot)) {
                identity_pending.extend(waiters);
            }
        }
    }
    // Only observed whole-move origins can re-key backing in the owning
    // caller. Direct identity relays themselves keep ordinary value ABI.
    #[derive(Clone, Copy)]
    struct RecommitOrigin {
        previous: CfgPointId,
        birth: CfgPointId,
    }
    let mut selected_returns = BTreeMap::<BodyKey, LocalReceiptChoice>::new();
    let mut selected_return_graph = Vec::<(BodyKey, Vec<SelectedReturnDependency>)>::new();
    let mut recommit_observers = BTreeMap::<(BodyKey, CfgPointId), BTreeSet<(BodyKey, usize)>>::new();
    let mut recommit_edges = BTreeMap::<(BodyKey, CfgPointId), Vec<(CfgPointId, Option<CfgPointId>)>>::new();
    let mut structured_returns = BTreeMap::new();
    let mut recommit_returns = BTreeSet::new();
    let mut ordinary_choices = BTreeSet::new();
    let mut ordinary_inline_roots = BTreeSet::new();
    let mut fallible_choices = BTreeSet::<(BodyKey, usize)>::new();
    let mut fallible_payloads = BTreeMap::new();
    let mut fallible_allocation_relays = BTreeSet::new();
    let mut fallible_prefixes = BTreeMap::new();
    let mut fallible_allocating_targets = BTreeMap::<BodyKey, BTreeSet<(BodyKey, usize)>>::new();
    if !fallible_call_requests.is_empty() {
        let allocation_leaf = |key: BodyKey| -> Option<(ScalarType, Vec<ByteSpan>)> {
            if key.2.is_some() || reservations.bodies.get(&key) != Some(&true) { return None; }
            let input = module_at(key.0)?;
            let ScalarItem::Function(function) = input.items.get(key.1)? else { return None; };
            if !crate::scalar::typecheck::is_module_private_name(&function.name)
                || !function.generic_parameters.is_empty() || !function.overload_arms.is_empty()
                || function.body.unsafe_context
            { return None; }
            let sites = input.calls.function_body(key.1, None)?;
            let [output] = sites.boundary.root_outputs.as_slice() else { return None; };
            if !sites.declared_unsafe_calls.is_empty()
                || !matches!(sites.boundary.parameters.as_slice(), [parameter] if parameter.ty == ScalarType::U64)
                || !matches!(output.ty, ScalarType::U64 | ScalarType::I32 | ScalarType::Bool)
            { return None; }
            let ([ScalarBlockItem::LocalBinding(last_allocation), ScalarBlockItem::Expression(result)], prefix) =
                function.body.items.split_at_checked(function.body.items.len().checked_sub(2)?)
                    .map(|(prefix, suffix)| (suffix, prefix))? else { return None; };
            if prefix.len() % 2 != 0 { return None; }
            let (_, cfg) = result_at(key, function)?;
            if cfg.allocations.len() != prefix.len() / 2 + 1 || !cfg.guarded_scalar_allocations().is_empty() {
                return None;
            }
            let root = sites.structure.blocks.get(sites.structure.root.0)?;
            let formal = parameter_binding_identity(input.source, function.span,
                root.span, &sites.boundary.parameters[0]);
            let mut by_span = cfg.allocations.iter().map(|owner| (owner.declaration_span, owner))
                .collect::<HashMap<_, _>>();
            if by_span.len() != cfg.allocations.len() { return None; }
            let mut allocations = Vec::new();
            for (index, pair) in prefix.chunks_exact(2).enumerate() {
                let [ScalarBlockItem::LocalBinding(allocation), ScalarBlockItem::Expression(observer @ ScalarExpression::Call { .. })] =
                    pair else { return None; };
                let BlockItemKind::Evaluation { .. } = &root.items.get(index * 2 + 1)?.kind else { return None; };
                allocations.push((allocation, Some(observer)));
            }
            allocations.push((last_allocation, None));
            let mut owners = Vec::new();
            for (index, &(allocation, _)) in allocations.iter().enumerate() {
                let [receiver] = allocation.receivers.as_slice() else { return None; };
                if !allocation.is_allocation || allocation.fallible_assignment.is_some()
                    || !matches!(allocation.value, ScalarExpression::Integer { ref value, span }
                        if *value == 0.into() && span == allocation.span)
                    || !matches!(&receiver.ty, ScalarType::RuntimeArray { element, .. } if ordinary_value(element))
                { return None; }
                owners.push(by_span.remove(&receiver.name_span)?);
                let BlockItemKind::Binding(region) = &root.items.get(index * 2)?.kind else { return None; };
                let BindingInitialization::Allocation { lengths } = &region.initialization else { return None; };
                let [length] = lengths.as_slice() else { return None; };
                if length.position != 0
                    || sites.structure.checked_types.expressions.get(&length.expression) != Some(&ScalarType::U64)
                    || !matches!(sites.prepared_plain_name(length.expression)?,
                        PlainNameIdentity::Lexical(binding) if binding == &formal)
                { return None; }
            }
            let spans = owners.iter().map(|owner| owner.declaration_span).collect::<Vec<_>>();
            if !cfg.observed_runtime_allocations.as_deref().is_some_and(|observed|
                observed.iter().copied().eq(spans.iter().map(|span| (span.start, span.end))))
            { return None; }
            // The signed corridor is ordinary subtraction of an authored
            // contextual integer and an exact truncation of the observed
            // extent. It never changes allocation size or dereferences data.
            let signed = if output.ty == ScalarType::I32 {
                let ScalarExpression::Binary { operator: BinaryOperator::Subtract, left, right, .. } = result else { return None; };
                if !matches!(left.as_ref(), ScalarExpression::Integer { value, .. } if i32::try_from(value.clone()).is_ok()) {
                    return None;
                }
                let ScalarExpression::Call { arguments, .. } = right.as_ref() else { return None; };
                let [argument] = arguments.as_slice() else { return None; };
                if !matches!(argument, ScalarExpression::Call { .. }) { return None; }
                let BlockItemKind::FinalOutput(slot) = &root.items.last()?.kind else { return None; };
                let OccurrenceNode::Expression(truncate) = sites.structure.edges.get(&(
                    OccurrenceParent::Expression(slot.expression), OccurrenceEdge::BinaryRight,
                ))? else { return None; };
                if sites.structure.checked_types.expressions.get(truncate) != Some(&ScalarType::I32) {
                    return None;
                }
                Some((left.as_ref(), right.as_ref()))
            } else { None };
            // Bool is exactly the comparison of the final authenticated
            // extent with a contextual U64 zero, with no extra effects.
            let bool_comparison = if output.ty == ScalarType::Bool {
                let ScalarExpression::Binary { operator: BinaryOperator::Equal, left, right, .. } = result else { return None; };
                if !matches!(left.as_ref(), ScalarExpression::Call { .. })
                    || !matches!(right.as_ref(), ScalarExpression::Integer { value, .. } if *value == 0.into())
                { return None; }
                let BlockItemKind::FinalOutput(slot) = &root.items.last()?.kind else { return None; };
                for edge in [OccurrenceEdge::BinaryLeft, OccurrenceEdge::BinaryRight] {
                    let OccurrenceNode::Expression(operand) = sites.structure.edges.get(&(
                        OccurrenceParent::Expression(slot.expression), edge,
                    ))? else { return None; };
                    if sites.structure.checked_types.expressions.get(operand) != Some(&ScalarType::U64) { return None; }
                }
                Some((left.as_ref(), right.as_ref()))
            } else { None };
            let mut extent = None;
            let mut literal = false;
            let mut truncate = None;
            let mut compared_result = None;
            let mut returned = false;
            let mut index = 0;
            let mut placeholder = false;
            let mut bound = false;
            let mut borrowed = None;
            for point in &cfg.initial_points {
                if point.successors.len() > 1 { return None; }
                match &point.kind {
                    CfgPointKind::Entry | CfgPointKind::ScopeEnter | CfgPointKind::ScopeExit
                    | CfgPointKind::Return => {}
                    CfgPointKind::Read { binding } | CfgPointKind::Bind { binding } if binding == &formal => {}
                    // The canonical CFG evaluates derive_binding's synthetic
                    // zero for each uninitialized runtime allocation.
                    CfgPointKind::Evaluate(value) if !placeholder
                        && allocations.get(index).is_some_and(|(allocation, _)| value == &allocation.value) =>
                        placeholder = true,
                    CfgPointKind::Bind { binding } if placeholder && !bound && owners.get(index) == Some(&binding) =>
                        bound = true,
                    CfgPointKind::Borrow { place, loan } if bound && borrowed.is_none()
                        && owners.get(index) == Some(&&place.binding)
                        && place.projections.is_empty() && loan.mode == ScalarReferenceMutability::Shared =>
                        borrowed = Some(point.id),
                    CfgPointKind::Call { output: 0, target: ResolvedCallTarget::Core(CoreOperationId::ArrayLen),
                        argument_points, expression } if borrowed.is_some()
                            && matches!(argument_points.as_slice(), [id] if Some(*id) == borrowed)
                            && allocations.get(index).is_some_and(|(_, observer)|
                                observer.map_or_else(
                                    || bool_comparison.is_none_or(|(call, _)| call == expression),
                                    |observer| observer == expression)) => {
                        index += 1;
                        if index == allocations.len() { extent = Some(point.id); }
                        placeholder = false;
                        bound = false;
                        borrowed = None;
                    }
                    CfgPointKind::Evaluate(value) if !literal && signed.is_some_and(|(left, _)| value == left) =>
                        literal = true,
                    CfgPointKind::Call { output: 0, target: ResolvedCallTarget::Core(CoreOperationId::IntTrunc),
                        expression, argument_points }
                        if truncate.is_none() && signed.is_some_and(|(_, trunc)| expression == trunc)
                            && matches!(argument_points.as_slice(), [point] if Some(*point) == extent) =>
                        truncate = Some(point.id),
                    CfgPointKind::Evaluate(value) if !literal && extent.is_some()
                        && bool_comparison.is_some_and(|(_, zero)| value == zero) =>
                        literal = true,
                    CfgPointKind::Evaluate(value) if compared_result.is_none() && value == result
                        && (truncate.is_some() || bool_comparison.is_some() && literal) =>
                        compared_result = Some(point.id),
                    CfgPointKind::ReturnOutput { output: 0, checked: false, value_point, .. }
                        if !returned && (if signed.is_some() || bool_comparison.is_some() { compared_result } else { extent }) == Some(*value_point) =>
                        returned = true,
                    _ => return None,
                }
            }
            (returned && index == allocations.len() && ((signed.is_none() && bool_comparison.is_none()) || literal))
                .then(|| (output.ty.clone(), spans))
        };
        let dependencies = |key: BodyKey| -> Option<Vec<BodyKey>> {
            if key.2.is_some() || reservations.bodies.get(&key) != Some(&true) { return None; }
            let input = module_at(key.0)?;
            let ScalarItem::Function(function) = input.items.get(key.1)? else { return None; };
            let sites = input.calls.function_body(key.1, None)?;
            let (_, cfg) = result_at(key, function)?;
            if !cfg.allocations.is_empty() || !cfg.guarded_scalar_allocations().is_empty()
                || !sites.declared_unsafe_calls.is_empty()
                || !sites.boundary.parameters.iter().all(|formal| ordinary_value(&formal.ty))
                || !matches!(sites.boundary.root_outputs.as_slice(), [output] if is_integer_type(&output.ty) || output.ty == ScalarType::Bool)
            { return None; }
            let root = sites.structure.blocks[sites.structure.root.0].span;
            let formals = sites.boundary.parameters.iter().map(|formal|
                parameter_binding_identity(input.source, function.span, root, formal)).collect::<HashSet<_>>();
            let mut callees = Vec::new();
            let mut has_output = false;
            for point in &cfg.initial_points {
                match &point.kind {
                    CfgPointKind::Entry | CfgPointKind::ScopeEnter | CfgPointKind::ScopeExit
                    | CfgPointKind::Branch { .. } | CfgPointKind::Join | CfgPointKind::Return => {}
                    CfgPointKind::ReturnOutput { output: 0, checked: false, .. } => has_output = true,
                    CfgPointKind::Read { binding } | CfgPointKind::Bind { binding } if formals.contains(binding) => {}
                    CfgPointKind::Evaluate(value) if neutral_scalar_evaluation(value) => {}
                    CfgPointKind::Call { output: 0,
                        target: ResolvedCallTarget::ModuleCallable { concrete: ConcreteCallSelection::Declaration, .. }, .. } => {
                        callees.push(target_body(&declarations, cfg, point.id)?);
                    }
                    _ => return None,
                }
            }
            has_output.then_some(callees)
        };
        let relay_prefix = |source: &SourceIdentity, function: &ScalarFunction, sites: &FunctionCallSites,
            cfg: &ScalarReferenceCfg, tail: CfgPointId| {
            let (_, prefix) = function.body.items.split_last()?;
            if prefix.len() % 2 != 0 { return None; }
            let observers = sites.call_occurrences.get(..prefix.len() / 2)?;
            let [formal] = sites.boundary.parameters.as_slice() else { return None; };
            let root = sites.structure.blocks.get(sites.structure.root.0)?;
            let formal = parameter_binding_identity(source, function.span, root.span, formal);
            if cfg.allocations.len() != observers.len() { return None; }
            let mut owner_by_span = cfg.allocations.iter().map(|owner| (owner.declaration_span, owner))
                .collect::<HashMap<_, _>>();
            if owner_by_span.len() != cfg.allocations.len() { return None; }
            let mut owners = Vec::new();
            let mut allocations = Vec::new();
            for (index, (items, observer)) in prefix.chunks_exact(2).zip(observers).enumerate() {
                let [ScalarBlockItem::LocalBinding(allocation), ScalarBlockItem::Expression(ScalarExpression::Call { .. })] = items else { return None; };
                let [receiver] = allocation.receivers.as_slice() else { return None; };
                if !allocation.is_allocation || allocation.fallible_assignment.is_some()
                    || !matches!(&allocation.value, ScalarExpression::Integer { value, span }
                        if *value == 0.into() && *span == allocation.span)
                    || !matches!(&receiver.ty, ScalarType::RuntimeArray { element, .. } if ordinary_value(element))
                    || !matches!(&root.items.get(index * 2 + 1)?.kind, BlockItemKind::Evaluation { expression }
                        if *expression == observer.ordinal)
                    || sites.sites.get(observer.site)?.target != ResolvedCallTarget::Core(CoreOperationId::ArrayLen)
                { return None; }
                let owner = owner_by_span.remove(&receiver.name_span)?;
                let BlockItemKind::Binding(region) = &root.items.get(index * 2)?.kind else { return None; };
                let BindingInitialization::Allocation { lengths } = &region.initialization else { return None; };
                let [length] = lengths.as_slice() else { return None; };
                if length.position != 0
                    || sites.structure.checked_types.expressions.get(&length.expression) != Some(&ScalarType::U64)
                    || !matches!(sites.prepared_plain_name(length.expression)?,
                        PlainNameIdentity::Lexical(binding) if binding == &formal)
                { return None; }
                owners.push(owner);
                allocations.push(allocation);
            }
            let spans = owners.iter().map(|owner| owner.declaration_span).collect::<Vec<_>>();
            if !spans.is_empty() && !cfg.observed_runtime_allocations.as_deref().is_some_and(|observed|
                observed.iter().copied().eq(spans.iter().map(|span| (span.start, span.end))))
            { return None; }
            let points = &cfg.initial_points;
            let mut predecessor = vec![None; tail.0.checked_add(1)?];
            for (index, candidate) in points.get(..tail.0)?.iter().enumerate() {
                if candidate.id.0 != index { return None; }
                let [next] = candidate.successors.as_slice() else { return None; };
                if next.0 <= index || predecessor.get_mut(next.0)?.replace(candidate).is_some() {
                    return None;
                }
            }
            let prior = |id: CfgPointId| predecessor.get(id.0).copied().flatten();
            let mut permitted = vec![false; tail.0];
            // Every earlier observing loan is confined to its own adjacent call.
            // Each prefix segment must run on the same fallthrough path.
            let mut next = tail;
            for (&owner, allocation) in owners.iter().zip(allocations).rev() {
                let observed = prior(next).filter(|candidate| matches!(candidate.kind, CfgPointKind::Call {
                        target: ResolvedCallTarget::Core(CoreOperationId::ArrayLen), output: 0, ..
                    }))?;
                let CfgPointKind::Call { argument_points, .. } = &observed.kind else { return None; };
                let [borrow] = argument_points.as_slice() else { return None; };
                let borrow = points.get(borrow.0)?;
                if borrow.successors.as_slice() != [observed.id]
                    || !matches!(&borrow.kind, CfgPointKind::Borrow { place, loan }
                        if &place.binding == owner && place.projections.is_empty()
                            && loan.mode == ScalarReferenceMutability::Shared)
                { return None; }
                let bind = prior(borrow.id).filter(|candidate|
                    matches!(&candidate.kind, CfgPointKind::Bind { binding } if binding == owner))?;
                let zero = prior(bind.id).filter(|candidate|
                    matches!(&candidate.kind, CfgPointKind::Evaluate(value) if value == &allocation.value))?;
                for id in [zero.id, bind.id, borrow.id, observed.id] { *permitted.get_mut(id.0)? = true; }
                next = zero.id;
                // Some prepared routes record the allocation's exact length
                // read as a separate point immediately before its placeholder.
                if let Some(length) = prior(next).filter(|candidate|
                    matches!(&candidate.kind, CfgPointKind::Read { binding } if binding == &formal))
                {
                    permitted[length.id.0] = true;
                    next = length.id;
                }
            }
            // No skipped effects before the computed expression. The
            // earlier checked extent loans are scalar observations only.
            if !points[..tail.0].iter().all(|candidate| match &candidate.kind {
                CfgPointKind::Entry | CfgPointKind::ScopeEnter => true,
                CfgPointKind::Bind { binding } if binding == &formal => true,
                _ => permitted[candidate.id.0],
            }) { return None; }
            Some(spans)
        };
        let relay = |key: BodyKey| -> Option<(BodyKey, OccurrenceOrdinal, Vec<ByteSpan>, ScalarType)> {
            if key.2.is_some() || reservations.bodies.get(&key) != Some(&true) { return None; }
            let input = module_at(key.0)?;
            let ScalarItem::Function(function) = input.items.get(key.1)? else { return None; };
            if !crate::scalar::typecheck::is_module_private_name(&function.name)
                || !function.generic_parameters.is_empty() || !function.overload_arms.is_empty()
                || function.body.unsafe_context
            { return None; }
            let (last, prefix) = function.body.items.split_last()?;
            if !matches!(last, ScalarBlockItem::Expression(ScalarExpression::Call { .. }))
                || prefix.len() % 2 != 0
            { return None; }
            let sites = input.calls.function_body(key.1, None)?;
            let [formal] = sites.boundary.parameters.as_slice() else { return None; };
            let root = sites.structure.blocks.get(sites.structure.root.0)?;
            let mut outputs = root.final_outputs();
            let output = outputs.next()?;
            if output.output != 0 || outputs.next().is_some() { return None; }
            let (occurrence, observers) = sites.call_occurrences.split_last()?;
            if occurrence.ordinal != output.expression || observers.len() != prefix.len() / 2 {
                return None;
            }
            let signature = sites.checked_call_signatures.get(&occurrence.ordinal)?;
            let [payload] = sites.boundary.root_outputs.as_slice() else { return None; };
            if formal.ty != ScalarType::U64
                || !matches!(payload.ty, ScalarType::U64 | ScalarType::I32)
                || signature.parameters.as_slice() != [ScalarType::U64]
                || !matches!(signature.outputs.outputs.as_slice(), [output] if output.ty == payload.ty)
                || !sites.declared_unsafe_calls.is_empty()
            { return None; }
            let (_, cfg) = result_at(key, function)?;
            if !cfg.guarded_scalar_allocations().is_empty() { return None; }
            let formal = parameter_binding_identity(input.source, function.span, root.span, formal);
            let points = &cfg.initial_points;
            let point = points.iter().find(|point| matches!(point.kind, CfgPointKind::Call {
                target: ResolvedCallTarget::ModuleCallable { .. }, ..
            }))?;
            let CfgPointKind::Call { output: 0, target: target @ ResolvedCallTarget::ModuleCallable {
                concrete: ConcreteCallSelection::Declaration, ..
            }, argument_points, .. } = &point.kind else { return None; };
            if target != &sites.sites.get(occurrence.site)?.target { return None; }
            let ([read], [output]) = (argument_points.as_slice(), point.successors.as_slice()) else { return None; };
            let read = points.get(read.0)?;
            let output = points.get(output.0)?;
            let spans = relay_prefix(input.source, function, sites, cfg, read.id)?;
            if !matches!(&read.kind, CfgPointKind::Read { binding } if binding == &formal)
                || read.successors.as_slice() != [point.id]
                || !matches!(output.kind, CfgPointKind::ReturnOutput { output: 0, checked: false, value_point, .. } if value_point == point.id)
                || !points[read.id.0..].iter().enumerate().all(|(index, candidate)| {
                    let index = read.id.0 + index;
                    candidate.id.0 == index
                        && points.get(index + 1).map_or(candidate.successors.is_empty(),
                            |next| candidate.successors.as_slice() == [next.id])
                        && match &candidate.kind {
                            CfgPointKind::ScopeExit | CfgPointKind::Return => true,
                            _ => [read.id, point.id, output.id].contains(&candidate.id),
                        }
                })
            { return None; }
            Some((target_body(&declarations, cfg, point.id)?, occurrence.ordinal,
                spans, payload.ty.clone()))
        };
        let mut memo = HashMap::new();
        let scalar_tail = |key: BodyKey| {
            if key.2.is_some() || reservations.bodies.get(&key) != Some(&true) { return None; }
            let input = module_at(key.0)?;
            let ScalarItem::Function(function) = input.items.get(key.1)? else { return None; };
            if !crate::scalar::typecheck::is_module_private_name(&function.name)
                || !function.generic_parameters.is_empty() || !function.overload_arms.is_empty()
            { return None; }
            let sites = input.calls.function_body(key.1, None)?;
            let (facts, cfg) = result_at(key, function)?;
            let [payload] = sites.boundary.root_outputs.as_slice() else { return None; };
            let (ScalarBlockItem::Expression(value), prefix) = function.body.items.split_last()? else { return None; };
            if prefix.len() % 2 != 0 || !crate::scalar::fallible_composite_expression(value) { return None; }
            let root = sites.structure.blocks.get(sites.structure.root.0)?;
            let BlockItemKind::FinalOutput(output) = &root.items.last()?.kind else { return None; };
            if root.items.len() != function.body.items.len() { return None; }
            if output.output != 0 || function.body.unsafe_context
                || !cfg.guarded_scalar_allocations().is_empty()
                || sites.call_occurrences.is_empty()
                || !matches!(sites.boundary.parameters.as_slice(), [formal] if formal.ty == ScalarType::U64)
            { return None; }
            let proof = ReferenceFlowBuilder::prove_guarded_numeric_expression(sites, cfg, value, output.expression, &payload.ty)?;
            let observer_count = prefix.len() / 2;
            if proof.calls.len().checked_add(observer_count)? != sites.call_occurrences.len() { return None; }
            let spans = if prefix.is_empty() {
                if !cfg.allocations.is_empty() { return None; }
                Vec::new()
            } else {
                let tail = facts?.owning_scalar_tail_entry?;
                relay_prefix(input.source, function, sites, cfg, tail)?
            };
            let dependencies = proof.calls.iter().map(|&(point, ordinal)| {
                let [output] = sites.checked_call_signatures.get(&ordinal)?.outputs.outputs.as_slice()
                    else { return None; };
                Some((target_body(&declarations, cfg, point)?, ordinal, output.ty.clone()))
            }).collect::<Option<Vec<_>>>()?;
            Some((proof, dependencies, payload.ty.clone(), spans))
        };
        let mut result_bounds = BTreeMap::<BodyKey, u64>::new();
        let mut allocated_sites = BTreeMap::new();
        let mut active = BTreeSet::new();
        enum BoundTransfer {
            Leaf(u64),
            Forward(BodyKey),
            Expression(GuardedNumericExpression, HashMap<OccurrenceOrdinal, BodyKey>),
        }
        enum Visit {
            Enter(BodyKey, (BodyKey, usize), Option<ScalarType>),
            Exit(BodyKey, BoundTransfer),
        }
        for (caller, source, cfg, call, ordinal, choice) in fallible_call_requests {
            let unsupported = || format!("fallible call initializer requires a checked allocation-free scalar callable in {source:?}");
            let target = target_body(&declarations, cfg, call).ok_or_else(unsupported)?;
            if allocation_free_integer_graph(target, &mut memo, dependencies) { continue; }
            allocated_sites.insert((caller, ordinal.0), target);
            if let Some(choice) = choice {
                fallible_choices.insert((caller, choice.0));
            }
            let mut work = vec![Visit::Enter(target, (caller, ordinal.0), None)];
            while let Some(task) = work.pop() {
                let (current, incoming, expected) = match task {
                    Visit::Enter(body, incoming, expected) => (body, incoming, expected),
                    Visit::Exit(body, transfer) => {
                        let bound = match transfer {
                            BoundTransfer::Leaf(bound) => bound,
                            BoundTransfer::Forward(child) => *result_bounds.get(&child)
                                .ok_or("missing sealed scalar relay result bound")?,
                            BoundTransfer::Expression(proof, callees) => proof.ordinary_arithmetic_bound(|site|
                                callees.get(&site).and_then(|target| result_bounds.get(target)).copied())
                                .ok_or("fallible scalar tail has no proved in-range result")?,
                        };
                        active.remove(&body);
                        result_bounds.insert(body, bound);
                        continue;
                    }
                };
                ordinary.transport_uses.entry(current).or_insert_with(|| Some(Vec::new()));
                fallible_allocating_targets.entry(current).or_default().insert(incoming);
                let check_payload = |actual: &ScalarType| {
                    if expected.as_ref().is_some_and(|expected| expected != actual) {
                        Err("sealed fallible allocation relay changes the result payload type".to_owned())
                    } else { Ok(()) }
                };
                if result_bounds.contains_key(&current) {
                    check_payload(fallible_payloads.get(&current).ok_or("missing completed fallible allocation payload")?)?;
                    continue;
                }
                if !active.insert(current) {
                    return Err("fallible allocating callable relay cycle requires an allocation leaf".into());
                }
                if let Some((actual, allocations)) = allocation_leaf(current) {
                    check_payload(&actual)?;
                    // For U64 an exact leaf returns the successful extent
                    // of a nonzero-size scalar array. The standard allocator
                    // limits that byte request to UINT32_MAX. I32 is at
                    // most that wide and an exact Bool is one bit.
                    let bound = if actual == ScalarType::Bool { 1 } else { u64::from(u32::MAX) };
                    work.push(Visit::Exit(current, BoundTransfer::Leaf(bound)));
                    fallible_payloads.insert(current, actual);
                    if allocations.len() > 1 { fallible_prefixes.insert(current, allocations); }
                } else if let Some((next, ordinal, allocation, actual)) = relay(current) {
                    check_payload(&actual)?;
                    work.push(Visit::Exit(current, BoundTransfer::Forward(next)));
                    work.push(Visit::Enter(next, (current, ordinal.0), Some(actual.clone())));
                    fallible_payloads.insert(current, actual);
                    fallible_allocation_relays.insert(current);
                    fallible_prefixes.insert(current, allocation);
                } else {
                    let (proof, mut callees, actual, spans) = scalar_tail(current).ok_or_else(unsupported)?;
                    check_payload(&actual)?;
                    callees.retain(|(target, _, _)| !allocation_free_integer_graph(*target, &mut memo, dependencies));
                    if callees.is_empty() { return Err(unsupported()); }
                    let sealed = callees.iter().map(|(target, ordinal, _)| (*ordinal, *target)).collect::<HashMap<_, _>>();
                    fallible_choices.insert((current, proof.expression.0));
                    work.push(Visit::Exit(current, BoundTransfer::Expression(proof, sealed)));
                    fallible_payloads.insert(current, actual);
                    fallible_allocation_relays.insert(current);
                    if !spans.is_empty() { fallible_prefixes.insert(current, spans); }
                    work.extend(callees.into_iter().rev().map(|(callee, ordinal, payload)|
                        Visit::Enter(callee, (current, ordinal.0), Some(payload))));
                }
            }
        }
        for (caller, proof) in fallible_expressions {
            if proof.ordinary_arithmetic_bound(|occurrence|
                allocated_sites.get(&(caller, occurrence.0)).and_then(|target| result_bounds.get(target)).copied()).is_none() {
                return Err("fallible checked addition has no proved in-range result".into());
            }
        }
        // Optional ordinary proofs may consume a checked body already
        // selected by a guarded use, but must not turn an unrelated ordinary
        // callable into a checked ABI. Commit all the expression's sites or
        // none: an unsupported sibling never gets a partial checked rewrite.
        for (caller, cfg, (inline_root, expressions)) in ordinary_expressions {
            let mut checked = BTreeMap::new();
            let mut marked = Vec::new();
            let complete = expressions.iter().all(|proof| {
                let mut has_allocating_call = false;
                let all_calls = proof.calls.iter().all(|&(point, ordinal)| {
                    let Some(target) = target_body(&declarations, cfg, point) else { return false; };
                    if fallible_allocating_targets.contains_key(&target) {
                        checked.insert(ordinal.0, target);
                        has_allocating_call = true;
                        true
                    } else {
                        allocation_free_integer_graph(target, &mut memo, dependencies)
                    }
                });
                if has_allocating_call { marked.push(proof.expression.0); }
                all_calls && proof.ordinary_arithmetic_bound(|occurrence|
                    checked.get(&occurrence.0).and_then(|target| result_bounds.get(target)).copied()).is_some()
            });
            if complete && !checked.is_empty() {
                ordinary_choices.extend(marked.into_iter().map(|ordinal| (caller, ordinal)));
                if let Some(root) = inline_root {
                    ordinary_inline_roots.insert((caller, root.0));
                }
                for (ordinal, target) in checked {
                    if module_at(caller.0).and_then(|input| input.calls.function_body(caller.1, caller.2))
                        .is_some_and(|sites| sites.allocation_length_call_targets.contains_key(&OccurrenceOrdinal(ordinal)))
                    {
                        ordinary.checked_length_uses.insert((caller, ordinal));
                    }
                    fallible_allocating_targets.get_mut(&target).expect("selected fallible target")
                        .insert((caller, ordinal));
                }
            }
        }
    }
    #[derive(Clone, Copy)]
    enum GuardedArrayRoute {
        Fresh(ClosedLiteralArray),
        Projected { recoverable: bool },
        Forward(OccurrenceOrdinal),
        Choice(OccurrenceOrdinal),
    }
    let guarded_array_cohort = |target: BodyKey| {
        // Pure forwards need not be present in the observation-only body map.
        // Read the same exact reserved prepared CFG used for scalar relays.
        if target.2.is_some() || reservations.bodies.get(&target) != Some(&true) { return None; }
        let input = module_at(target.0)?;
        let ScalarItem::Function(function) = input.items.get(target.1)? else { return None; };
        let sites = input.calls.function_body(target.1, None)?;
        let (facts, cfg) = result_at(target, function)?;
        if !crate::scalar::typecheck::is_module_private_name(&function.name) || function.body.unsafe_context
            || !sites.declared_unsafe_calls.is_empty()
        { return None; }
        let ([formal], [output]) = (sites.boundary.parameters.as_slice(), sites.boundary.root_outputs.as_slice())
        else { return None; };
        if formal.ty != ScalarType::U64 || !matches!(output.ty, ScalarType::RuntimeArray { .. }) { return None; }
        if let Some(LiteralArrayRoute::FreshLeaf { allocation, output: occurrence }) =
            facts.and_then(AggregateFlowResult::proved_literal_array_route)
        {
            let route = ClosedLiteralArray::FreshLeaf {
                receipt: OriginalArrayReceipt { origin: allocation.bind, allocation: (allocation.position.block.0, allocation.position.item) },
                length_occurrence: allocation.length_occurrence.0, extent: allocation.extent, output: occurrence.0,
            };
            let signed = (|| {
                if allocation.position.block != sites.structure.root { return None; }
                let ScalarBlockItem::LocalBinding(binding) = function.body.items.get(allocation.position.item)? else { return None; };
                let [receiver] = binding.receivers.as_slice() else { return None; };
                let CfgPointKind::Bind { binding: identity } = &cfg.points.get(allocation.bind.0)?.kind else { return None; };
                if !binding.is_allocation || receiver.name_span != identity.declaration_span
                    || !same_runtime_array_type(&receiver.ty, &output.ty) { return None; }
                let ScalarType::RuntimeArray { element, .. } = &receiver.ty else { return None; };
                ordinary_value(element).then_some(element.as_ref())
            })();
            return (allocation.extent == FreshArrayExtent::Formal)
                .then_some((GuardedArrayRoute::Fresh(route), Vec::new(), &output.ty, signed));
        }
        if let Some(plan) = projected_returns.get(&target) {
            let returned = plan.returning.as_ref()?;
            let element = plan.elements.get(&returned.field)?;
            return Some((GuardedArrayRoute::Projected { recoverable: plan.recover_standard_origin }, Vec::new(), &output.ty, Some(element)));
        }
        let root = sites.structure.blocks.get(sites.structure.root.0)?;
        let [item] = root.items.as_slice() else { return None; };
        let BlockItemKind::FinalOutput(final_value) = &item.kind else { return None; };
        if final_value.output != 0 || !cfg.allocations.is_empty() || !cfg.guarded_scalar_allocations().is_empty() {
            return None;
        }
        if let Some((choice, paths)) = facts.and_then(|facts| facts.guarded_array_producer_choice.as_ref()) {
            if *choice != final_value.expression || paths.len() != sites.call_occurrences.len() {
                return None;
            }
            let dependencies = paths.iter().map(|&(point, occurrence)|
                Some((target_body(&declarations, cfg, point)?, occurrence)))
                .collect::<Option<Vec<_>>>()?;
            return Some((GuardedArrayRoute::Choice(*choice), dependencies, &output.ty, None));
        }
        let [call] = sites.call_occurrences.as_slice() else { return None; };
        if final_value.expression != call.ordinal { return None; }
        let signature = sites.checked_call_signatures.get(&call.ordinal)?;
        if signature.parameters.as_slice() != [ScalarType::U64]
            || !matches!(signature.outputs.outputs.as_slice(), [actual] if same_runtime_array_type(&actual.ty, &output.ty))
        { return None; }
        let points = &cfg.initial_points;
        let site = &sites.sites.get(call.site)?.target;
        let point = points.iter().find(|point| matches!(&point.kind, CfgPointKind::Call {
            target, output: 0, ..
        } if target == site))?;
        let CfgPointKind::Call { target: ResolvedCallTarget::ModuleCallable {
            concrete: ConcreteCallSelection::Declaration, ..
        }, argument_points, .. } = &point.kind else { return None; };
        let ([read], [returned]) = (argument_points.as_slice(), point.successors.as_slice()) else { return None; };
        let formal = parameter_binding_identity(input.source, function.span, root.span, formal);
        if !matches!(&points.get(read.0)?.kind, CfgPointKind::Read { binding } if binding == &formal)
            || points.get(read.0)?.successors.as_slice() != [point.id]
            || !matches!(points.get(returned.0)?.kind, CfgPointKind::ReturnOutput { output: 0, value_point, checked: false, .. }
                if value_point == point.id)
            || !points.iter().enumerate().all(|(index, candidate)| {
                candidate.id.0 == index
                    && points.get(index + 1).map_or(candidate.successors.is_empty(), |next| candidate.successors.as_slice() == [next.id])
                    && match &candidate.kind {
                        CfgPointKind::Entry | CfgPointKind::ScopeEnter | CfgPointKind::ScopeExit | CfgPointKind::Return => true,
                        CfgPointKind::Bind { binding } if binding == &formal => true,
                        _ => [*read, point.id, *returned].contains(&candidate.id),
                    }
            })
        { return None; }
        Some((GuardedArrayRoute::Forward(call.ordinal), vec![(target_body(&declarations, cfg, point.id)?, call.ordinal)], &output.ty, None))
    };
    let invalid = || "guarded owned array call requires an exact private fresh dynamic producer or sealed forwarding path".to_owned();
    let mut guarded_array_cohorts = BTreeMap::<BodyKey, (GuardedArrayRoute, &ScalarType, BTreeSet<(BodyKey, usize)>)>::new();
    let mut signed_descriptor_sources = HashMap::<BodyKey, &ScalarType>::new();
    let mut unsigned_descriptor_parents = HashSet::<BodyKey>::new();
    let mut waiting = BTreeMap::<BodyKey, Vec<BodyKey>>::new();
    let mut unresolved = BTreeMap::<BodyKey, usize>::new();
    let mut ready = Vec::new();
    let mut groups = Vec::new();
    let mut groups_by_target = BTreeMap::<BodyKey, Vec<usize>>::new();
    let guarded_targets = if projected_returns.is_empty() {
        Vec::new()
    } else {
        guarded_array_requests.iter().map(|(_, cfg, point, _)|
            target_body(&declarations, cfg, *point).ok_or_else(invalid)).collect::<Result<Vec<_>, _>>()?
    };
    let mut descriptor_children = BTreeMap::new();
    let mut pending = guarded_array_requests.into_iter().map(|(caller, cfg, point, occurrence)|
        Ok((target_body(&declarations, cfg, point).ok_or_else(invalid)?, (caller, occurrence.0), None)))
        .collect::<Result<Vec<_>, String>>()?;
    let mut ordinary_array_receivers = BTreeMap::new();
    for (caller, cfg, root, receiver, paths, demanded, projected_index) in ordinary_array_requests {
        let Some(arms) = paths.iter().map(|&(point, call)|
            Some((target_body(&declarations, cfg, point)?, (caller, call.0))))
            .collect::<Option<Vec<_>>>() else {
            if demanded { return Err(invalid()); }
            continue;
        };
        let projected_index = projected_index && !projected_returns.is_empty()
            && arms.iter().all(|(target, _)| projected_returns.contains_key(target));
        if demanded || projected_index {
            ordinary_array_receivers.insert((caller, root.0), (receiver, paths));
            pending.extend(arms.into_iter().map(|(target, site)| (target, site, None)));
        } else {
            let group = groups.len();
            for &(target, _) in &arms {
                groups_by_target.entry(target).or_default().push(group);
            }
            groups.push(Some(((caller, root.0), receiver, paths, arms)));
        }
    }
    // First collect each reachable shape once, recording all exact incoming
    // call occurrences including shared suffixes and duplicate targets.
    while let Some((target, incoming, expected)) = pending.pop() {
        if let Some((_, ty, sites)) = guarded_array_cohorts.get_mut(&target) {
            if expected.is_some_and(|expected| !same_runtime_array_type(expected, ty)) { return Err(invalid()); }
            sites.insert(incoming);
            continue;
        }
        let (route, dependencies, ty, signed) = guarded_array_cohort(target).ok_or_else(invalid)?;
        if expected.is_some_and(|expected| !same_runtime_array_type(expected, ty)) { return Err(invalid()); }
        // Once any arm selects the private descriptor ABI, the receiver is an
        // atomic cohort: enroll every mutually exclusive arm before the use
        // census. Each group and each target edge is visited at most once.
        for group in groups_by_target.remove(&target).into_iter().flatten() {
            if let Some((site, receiver, paths, arms)) = groups[group].take() {
                ordinary_array_receivers.insert(site, (receiver, paths));
                pending.extend(arms.into_iter().map(|(target, site)| (target, site, None)));
            }
        }
        ordinary.transport_uses.entry(target).or_insert_with(|| Some(Vec::new()));
        guarded_array_cohorts.insert(target, (route, ty, BTreeSet::from([incoming])));
        if dependencies.is_empty() {
            if !matches!(route, GuardedArrayRoute::Fresh(_) | GuardedArrayRoute::Projected { .. }) { return Err(invalid()); }
            if let Some(element) = signed {
                signed_descriptor_sources.insert(target, element);
            }
            ready.push(target);
        } else {
            unresolved.insert(target, dependencies.len());
            if !projected_returns.is_empty() {
                descriptor_children.insert(target, dependencies.iter().map(|(child, _)| *child).collect::<Vec<_>>());
            }
            for (child, occurrence) in dependencies {
                waiting.entry(child).or_default().push(target);
                pending.push((child, (target, occurrence.0), Some(ty)));
            }
        }
    }
    if !projected_returns.is_empty() {
        let mut guarded = guarded_targets;
        let mut seen = BTreeSet::new();
        while let Some(target) = guarded.pop() {
            if !seen.insert(target) { continue; }
            if guarded_array_cohorts.get(&target).is_some_and(|(route, ..)|
                matches!(route, GuardedArrayRoute::Projected { recoverable: false }))
            {
                return Err("fallible receiver cannot use an ordinary projected result producer".into());
            }
            guarded.extend(descriptor_children.get(&target).into_iter().flatten().copied());
        }
    }
    // Only fresh leaves seed completion. A relay/selection is authorized
    // after every alternative drains; an ungrounded cycle cannot do so.
    while let Some(grounded) = ready.pop() {
        let signed = signed_descriptor_sources.get(&grounded).copied();
        for parent in waiting.remove(&grounded).into_iter().flatten() {
            if signed.is_none() {
                unsigned_descriptor_parents.insert(parent);
            }
            let remaining = unresolved.get_mut(&parent).ok_or_else(invalid)?;
            *remaining -= 1;
            if *remaining == 0 {
                unresolved.remove(&parent);
                // Existing closure requires exact type equality on every
                // dependency. Reuse the evidenced kind from a child, not
                // an inferred property of the caller/return declaration.
                if !unsigned_descriptor_parents.remove(&parent) {
                    signed_descriptor_sources.insert(parent, signed.ok_or_else(invalid)?);
                }
                ready.push(parent);
            }
        }
    }
    if !unresolved.is_empty() { return Err(invalid()); }
    ordinary.census(reservations, &module_at, &declarations);
    for (target, (_, _, sites)) in &guarded_array_cohorts {
        let observed = ordinary.transport_uses.get(target).and_then(Option::as_ref)
            .ok_or("guarded owned array cohort has an unknown use")?
            .iter().copied().collect::<BTreeSet<_>>();
        if !sites.is_subset(&observed) { return Err(invalid()); }
        if !observed.is_subset(sites) {
            return Err("guarded owned array cohort has a non-guarded use".into());
        }
    }
    let mut ordinary_fallible_calls = BTreeSet::new();
    for (target, calls) in &fallible_allocating_targets {
        let unsupported = || "fallible allocating callable requires exclusively checked fallible initializer uses or sealed ordinary scalar bindings".to_owned();
        let observed = ordinary.transport_uses.get(target).and_then(Option::as_ref)
            .ok_or_else(unsupported)?.iter().copied().collect::<BTreeSet<_>>();
        if !calls.is_subset(&observed) { return Err(unsupported()); }
        for site in observed.difference(calls) {
            if !ordinary_fallible_candidates.contains(site) { return Err(unsupported()); }
            ordinary_fallible_calls.insert(*site);
        }
    }
    let mut outgoing = BTreeSet::new();
    let mut pending = Vec::new();
    outgoing.extend(multi_producers.keys().chain(multi_forwarders.keys()).copied());
    let mut callers = BTreeMap::<BodyKey, Vec<BodyKey>>::new();
    let mut forward_edges = BTreeMap::new();
    let mut conditional_forward_edges = BTreeMap::<_, BTreeSet<_>>::new();
    let mut modes = BTreeMap::<(BodyKey, usize), (bool, bool)>::new();
    let mut seed_targets = BTreeMap::<BodyKey, BTreeSet<(BodyKey, usize)>>::new();
    let mut input_users = BTreeMap::<(BodyKey, usize), Vec<(BodyKey, CfgPointId, usize, ArgumentProvenance, &BTreeSet<Option<InputOrigin>>) >>::new();
    let mut array_callsites = Vec::new();
    let mut literal_array_callers = Vec::new();
    let mut widened_return_requirements = Vec::new();
    let mut widened_owning_roundtrips = Vec::new();
    let mut widened_owning_receives = Vec::new();
    let mut returned_extent_requirements = Vec::new();
    let mut formal_extent_requirements = Vec::new();
    let mut borrowed_extent_requirements = Vec::new();
    let mut widened_borrowed_extent_requirements = Vec::new();
    let mut borrowed_extent_callers = Vec::new();
    let mut returned_index_requirements = Vec::new();
    let mut array_leaves = BTreeSet::new();
    let mut array_neighbors = BTreeMap::<BodyKey, BTreeSet<BodyKey>>::new();
    let mut result = ClosedAggregates::default();

    for (&key, body) in &bodies {
        if let Some(facts) = body.facts {
            // Borrow only completed caller proofs during this existing pass.
            // BTreeMap order preserves enrollment precedence at finalization.
            widened_owning_receives.extend(facts.widened_owning_receives.iter()
                .map(|&(point, call, owner, receiver, replace)| (key, body, point, call, owner, receiver, replace)));
            if let Some((call, install, owner)) = facts.widened_owning_roundtrip {
                widened_owning_roundtrips.push((key, body.source, call.0, install, owner));
            }
            if let Some((_, output)) = facts.widened_literal_factory {
                widened_return_requirements.push((key, body.source, output));
            }
            if let Some(index) = facts.literal_array_index_required {
                returned_index_requirements.push((key, body, index));
            }
            if facts.array_formal_extent_required {
                formal_extent_requirements.push((key, body.source));
            }
            for &(point, call, owner) in &facts.widened_borrowed_extent_calls {
                widened_borrowed_extent_requirements.push((key, body.source, call, owner));
                if body.is_monomorphic && key.2.is_none() {
                    borrowed_extent_callers.push((key, body, point, call, owner, BorrowedExtentSource::WidenedCurrent));
                }
            }
            if facts.borrowed_extent_observer.is_some() {
                borrowed_extent_requirements.push((key, body.source));
            }
            if let Some((point, call, owner, alias)) = facts.borrowed_extent_call.filter(|_| body.is_monomorphic && key.2.is_none()) {
                borrowed_extent_callers.push((key, body, point, call, owner, BorrowedExtentSource::Allocation(alias)));
            }
            if let Some(occurrence) = facts.literal_array_extent_required {
                returned_extent_requirements.push((key, body, occurrence));
            }
            if let Some(route) = facts.proved_literal_array_caller(key, body.is_monomorphic) {
                literal_array_callers.push((key, body, route));
            }

            if body.is_monomorphic {
                if !facts.widened_fixed_copies.is_empty() {
                    result.bodies.entry(key).or_default().widened_fixed_copies = facts.widened_fixed_copies.clone();
                }
                if !facts.widened_join_receivers.is_empty() || !facts.widened_join_replacements.is_empty() {
                    let plan = result.bodies.entry(key).or_default();
                    plan.widened_join_arms = facts.widened_join_arms.clone();
                    plan.widened_join_receivers = facts.widened_join_receivers.clone();
                    plan.widened_join_replacements = facts.widened_join_replacements.clone();
                }
                if !facts.widened_rebinds.is_empty() {
                    result.bodies.entry(key).or_default().widened_rebinds = facts.widened_rebinds.clone();
                }
                if let Some(proof) = facts.scalar_descriptor_assignment {
                    result.bodies.entry(key).or_default().scalar_descriptor_assignment = Some(proof);
                }
            }
            if body.is_monomorphic && !facts.array_rebinds.is_empty() {
                array_callsites.push((key, body.cfg, facts));
            }
            if body.is_monomorphic && !facts.array_invalid && !facts.array_returns.is_empty() {
                if let Some(mut dependencies) = grounded_array_return_dependencies(
                    key,
                    &facts.array_returns,
                    |point| {
                        let target = target_body(&declarations, body.cfg, point)?;
                        if facts.array_conditional_forwarded && target != key
                            && !bodies.get(&target).and_then(|callee| callee.facts)
                                .is_some_and(|callee| callee.array_neutral)
                        {
                            return None;
                        }
                        Some(target)
                    },
                ) {
                    if dependencies.is_empty() {
                        array_leaves.insert(key);
                    } else {
                        dependencies.remove(&key);
                        array_neighbors.insert(key, dependencies);
                    }
                }
            }
            for (&(point, ordinal, slot, moved), origins) in &facts.inputs {
                if let Some(target) = target_body(&declarations, body.cfg, point) {
                    let receiver = (target, slot);
                    input_users.entry(receiver).or_default().push((key, point, ordinal, moved, origins));
                    let mode = modes.entry(receiver).or_default();
                    for source in origins {
                        match *source {
                            Some(InputOrigin::Owner(OwnerSource::Call(producer)) | InputOrigin::Immediate(producer)) => {
                                if let Some(&owning_slot) = identity_relays.get(&target) {
                                    let whole_move = match (*source, moved) {
                                        (Some(InputOrigin::Owner(_)), ArgumentProvenance::WholeMove(moved))
                                            if origins.len() == 1 && slot == owning_slot => Some(moved),
                                        _ => None,
                                    };
                                    recommit_edges.entry((key, producer)).or_default().push((point, whole_move));
                                } else if let Some(origin) = target_body(&declarations, body.cfg, producer) {
                                    if identity_relays.contains_key(&origin) {
                                        recommit_observers.entry((key, producer)).or_default().insert(receiver);
                                    } else {
                                        seed_targets.entry(origin).or_default().insert(receiver);
                                    }
                                }
                            }
                            Some(InputOrigin::Plain(_)) => mode.1 = true,
                            _ => {}
                        }
                    }
                    let forwarded = facts.multi_formal_forward.get(&(point, ordinal, slot)).copied()
                        .or_else(|| facts.formal_forward.and_then(|(formal, call, forward_ordinal, forward_slot)|
                            ((point, ordinal, slot) == (call, forward_ordinal, forward_slot)).then_some(formal)));
                    if let Some(formal) = forwarded {
                        if forward_edges.insert((key, formal), (target, slot)).is_some_and(|known| known != (target, slot)) {
                            return Err(format!("aggregate formal has multiple straight-line destinations in {:?}", body.source));
                        }
                    }
                    if let Some(&formal) = facts.conditional_formal_inputs.get(&(point, ordinal, slot)) {
                        conditional_forward_edges.entry((key, formal)).or_default().insert((target, slot));
                    }
                }
            }
        }
        let sealed_mixed = body.facts.and_then(|facts| facts.selected_mixed.clone());
        let requires_mixed_route = sealed_mixed.is_some();
        if requires_mixed_route || matches!(body.sites.boundary.root_outputs.as_slice(),
            [output] if matches!(output.ty, ScalarType::Struct(_)))
        {
            if let Some(choice) = sealed_mixed.or_else(|| body.local_receipt_choice(|point| {
                let target = target_body(&declarations, body.cfg, point)?;
                identity_relays.get(&target).copied()
            })) {
                // Every cyclic component member has an outgoing internal edge.
                // Check its own signature once, not once per incoming edge.
                let ordinary_parameters = body.sites.boundary.parameters.iter()
                    .all(|parameter| ordinary_value(&parameter.ty));
                let dependencies: Option<Vec<_>> = choice.all_producers().map(|&point| {
                    let target = target_body(&declarations, body.cfg, point)?;
                    let callee = bodies.get(&target)?;
                    if callee.has_mixed_struct_result() { return None; }
                    let primary = choice.leaves.contains(&point);
                    let ordinal = body.facts?.calls.get(&point)?;
                    let recursive_allowed = primary && !body.sites.declared_unsafe_calls.contains(&ordinal.0)
                        && ordinary_parameters;
                    Some(SelectedReturnDependency { target, primary, recursive_allowed })
                }).collect();
                if let Some(dependencies) = dependencies {
                    selected_return_graph.push((key, dependencies));
                    selected_returns.insert(key, choice);
                    continue;
                }
            }
        }
        if requires_mixed_route {
            return Err("sealed mixed selected return has missing checked dependencies".into());
        }
        if let Some(shape) = body.structured_owner_return().filter(StructuredOwnerReturn::has_owning_leaf) {
            for &leaf in &shape.leaves {
                if let Some(target) = target_body(&declarations, body.cfg, leaf) {
                    callers.entry(target).or_default().push(key);
                }
            }
            if !shape.local.is_empty() && outgoing.insert(key) {
                pending.push(key);
            }
            structured_returns.insert(key, shape);
        }
        for source in body.return_owners().flatten() {
            match source {
                OwnerSource::Formal(_) | OwnerSource::CallOutput(..) => {}
                OwnerSource::Allocation(_) => {
                    if outgoing.insert(key) {
                        pending.push(key);
                    }
                }
                OwnerSource::Call(point) => {
                    if let Some(target) = target_body(&declarations, body.cfg, point) {
                        if identity_relays.contains_key(&target) {
                            recommit_returns.insert((key, point));
                        } else {
                            callers.entry(target).or_default().push(key);
                        }
                    }
                }
            }
        }
    }
    let mut selected_return_waiters = HashMap::<BodyKey, Vec<usize>>::new();
    let mut selected_return_groups = Vec::new();
    for (members, dependencies) in selected_return_components(&selected_return_graph) {
        let group = selected_return_groups.len();
        selected_return_groups.push((members, dependencies.len()));
        for dependency in dependencies {
            selected_return_waiters.entry(dependency).or_default().push(group);
        }
    }
    drop(selected_return_graph);
    let mut recommitted = BTreeMap::<(BodyKey, CfgPointId), RecommitOrigin>::new();
    let mut recommit_waiting = BTreeMap::<BodyKey, Vec<_>>::new();
    for &(caller, producer) in recommit_edges.keys() {
        if let Some(target) = target_body(&declarations, bodies[&caller].cfg, producer) {
            recommit_waiting.entry(target).or_default().push((caller, producer));
        }
    }
    let mut recommit_pending = Vec::new();
    // Only independently allocated owners seed the two worklists. A wrapper
    // becomes an owning producer when its returned recommit has such a seed.
    // Each observed call edge is consumed once, including through wrapper chains.
    // A selected return group waits for every distinct external branch or
    // sibling producer; internal checked recursive edges never seed a group.
    loop {
        if let Some(target) = pending.pop() {
            if let Some(body_callers) = callers.remove(&target) {
                for caller in body_callers {
                    if outgoing.insert(caller) {
                        pending.push(caller);
                    }
                }
            }
            if let Some(waiters) = selected_return_waiters.remove(&target) {
                for group in waiters {
                    let (members, remaining) = &mut selected_return_groups[group];
                    *remaining -= 1;
                    if *remaining == 0 {
                        for &member in members.iter() {
                            if outgoing.insert(member) {
                                pending.push(member);
                            }
                        }
                    }
                }
            }
            if let Some(sites) = recommit_waiting.remove(&target) {
                recommit_pending.extend(sites);
            }
            continue;
        }
        let Some(node @ (caller, producer)) = recommit_pending.pop() else { break };
        let Some(edges) = recommit_edges.remove(&node) else { continue };
        let body = &bodies[&caller];
        let facts = body.facts.expect("recommit input required caller facts");
        let unsupported = || format!("aggregate recommit has no exact local whole-owner route in {:?}", body.source);
        let [(consumer, Some(moved))] = edges.as_slice() else { return Err(unsupported()); };
        let (consumer, moved) = (*consumer, *moved);
        let points = &body.cfg.points;
        let (original_bind, binding) = facts.direct_receipt_bindings.get(&producer).ok_or_else(unsupported)?;
        let (result_bind, _) = facts.direct_receipt_bindings.get(&consumer).ok_or_else(unsupported)?;
        let birth = recommitted.get(&node).map_or(producer, |origin| origin.birth);
        let root = points[0].scope;
        if !body.is_monomorphic || producer >= *original_bind || *original_bind >= moved || moved >= consumer
            || consumer >= *result_bind
            || [producer, *original_bind, moved, consumer, *result_bind].iter().any(|point| points[point.0].scope != root)
            || !matches!(&points[moved.0].kind, CfgPointKind::Move { owner, place, .. }
                if owner == binding && place.binding == *binding && place.projections.is_empty())
            || facts.conditional_input_barriers.range(producer..=*result_bind).next().is_some()
            || !facts.calls.contains_key(&producer) || !facts.calls.contains_key(&consumer)
        {
            return Err(unsupported());
        }
        // This relay must return the caller's descriptor, not the ordinary
        // parameter copy in a callee-owned stack slot.
        let relay = target_body(&declarations, body.cfg, consumer).filter(|relay| identity_relays.contains_key(relay))
            .ok_or_else(unsupported)?;
        let slot = identity_relays[&relay];
        let callee_parameters = &bodies[&relay].sites.boundary.parameters;
        if callee_parameters.len() > 1 {
            let CfgPointKind::Call { argument_points, .. } = &points[consumer.0].kind else { return Err(unsupported()) };
            let first = argument_points.first().and_then(|first| points.get(first.0)).ok_or_else(unsupported)?;
            let ordinal = facts.calls[&consumer];
            let parameters: Vec<_> = callee_parameters.iter().map(|parameter| parameter.ty.clone()).collect();
            if first.id <= *original_bind
                || exact_owning_call_arguments(points, first, root, body.sites, ordinal, &parameters,
                binding, &callee_parameters[slot].ty).map(|(point, slot, moved)| (point.id, slot, moved))
                != Some((consumer, slot, moved))
            {
                return Err(unsupported());
            }
        }
        if recommitted.insert((caller, consumer), RecommitOrigin { previous: producer, birth }).is_some() {
            return Err(unsupported());
        }
        result.bodies.entry(relay).or_default().identity_relay = Some(slot);
        let recommitted_value = (caller, consumer);
        if recommit_returns.contains(&recommitted_value) && outgoing.insert(caller) {
            pending.push(caller);
        }
        recommit_pending.push(recommitted_value);
        if let Some(observers) = recommit_observers.remove(&recommitted_value) {
            for receiver in observers {
                modes.get_mut(&receiver).expect("indexed recommit receiver").0 = true;
            }
        }
    }

    for (key, cfg, facts) in array_callsites {
        for &(call, _, destination) in facts.array_rebinds.values() {
            let Some((ordinal, _, _)) = facts.array_calls.get(&call) else { continue };
            let Some(callee) = target_body(&declarations, cfg, call) else { continue };
            if array_leaves.contains(&callee)
                || array_neighbors.get(&callee).is_some_and(|deps| deps.is_subset(&array_leaves))
            {
                let previous = result.bodies.entry(key).or_default()
                    .same_array_rebinds.insert(ordinal.0, destination.0);
                if previous.is_some_and(|previous| previous != destination.0) {
                    return Err(format!("ambiguous checked array rebind destination in {key:?}"));
                }
            }
        }
        if facts.local_array_failure_arms.is_empty() {
            continue;
        }
        let Some(plan) = result.bodies.get_mut(&key) else { continue };
        let mut failed = facts.local_array_failure_arms.iter().filter_map(|(arm, site)| {
            site.map(|site| (arm, site))
        });
        let Some((arm, allocation)) = failed.next() else { continue };
        if failed.next().is_some() {
            continue;
        }
        let CfgPointKind::Bind { binding } = &cfg.points[allocation.0].kind else { continue };
        let mut matching = facts.array_rebinds.values().filter(|(_, target, _)| target == binding);
        if !matching.all(|(point, _, destination)| {
            facts.array_calls.get(point).is_some_and(|(ordinal, _, _)|
                plan.same_array_rebinds.get(&ordinal.0) == Some(&destination.0))
        }) {
            continue;
        }
        let Some(&position) = facts.allocation_slots.get(&allocation) else { continue };
        plan.local_array_failure = Some(ClosedLocalArrayRelease {
            receipt: OriginalArrayReceipt { origin: allocation, allocation: position },
            arm: *arm,
        });
    }
    let checked_backing_uses = (!projected_checked_returns.is_empty()).then(||
        CheckedBackingUseCensus::collect(reservations, &module_at, &declarations, initializers.clone()))
        .transpose()?;
    let seal_projected_checked_routes = |result: &mut ClosedAggregates| {
        if let Some(uses) = &checked_backing_uses {
            let mut routes = Vec::new();
            let mut wrapper_claims = BTreeMap::<BodyKey, BTreeMap<usize, usize>>::new();
            let mut dependent_routes = BTreeMap::<BodyKey, Vec<usize>>::new();
            let mut receiver_indices = BTreeMap::new();
            let mut receiver_aliases = BTreeMap::new();
            let mut relay_leaves = BTreeMap::new();
            'projected: for (&producer, plan) in projected_checked_returns {
                if result.bodies.contains_key(&producer) { continue; }
                let Some(declaration) = module_at(producer.0).and_then(|row| row.calls.function_body(producer.1, producer.2))
                    else { continue; };
                let [output] = declaration.boundary.root_outputs.as_slice() else { continue; };
                let ScalarType::CheckedReference { mutability: mode, .. } = output.ty else { continue; };
                let mut pending = vec![producer];
                let mut visited = BTreeSet::from([producer]);
                let mut wrappers = BTreeMap::<BodyKey, BTreeSet<usize>>::new();
                let mut receivers = Vec::new();
                while let Some(current) = pending.pop() {
                    let identity = (current.0, current.1);
                    if uses.opaque || uses.excluded.contains(&identity) || uses.exact_external_uses.contains(&current) {
                        continue 'projected;
                    }
                    let Some(sites) = uses.consumers.get(&current) else { continue 'projected; };
                    for site in sites {
                        if !site.closed || projected_checked_returns.contains_key(&site.body) {
                            continue 'projected;
                        }
                        let Some(input) = module_at(site.body.0) else { continue 'projected; };
                        let Some(ScalarItem::Function(function)) = input.items.get(site.body.1)
                            else { continue 'projected; };
                        let authored = match site.body.2 {
                            Some(arm) => function.overload_arms.get(arm),
                            None => Some(function),
                        };
                        let Some(authored) = authored else { continue 'projected; };
                        let Some(body_sites) = input.calls.function_body(site.body.1, site.body.2)
                            else { continue 'projected; };
                        let Some((facts, cfg)) = result_at(site.body, function) else { continue 'projected; };
                        let caller = Body { facts, cfg, sites: body_sites, source: input.source,
                            is_monomorphic: true, supports_input_result: false };
                        let found = caller.cfg.primary_call_point(site.occurrence);
                        let use_point = found.filter(|&point| target_body(&declarations, caller.cfg, point) == Some(current))
                            .and_then(|point| {
                                let index = if body_sites.call_occurrences.len() > 1 {
                                    receiver_indices.entry(site.body).or_insert_with(|| selected_receiver_index(&caller)).as_ref()
                                } else { None };
                                let aliases = receiver_aliases.entry(site.body).or_insert_with(std::cell::OnceCell::new);
                                classify_closed_projected_use(&caller, site.occurrence, point, index, aliases, mode)
                            });
                        if let Some(receive) = use_point {
                            if plan.checked_indexed_alternatives.as_ref().is_some_and(|choice| !choice.nulls.is_empty())
                                && !receive.optional()
                            { continue 'projected; }
                            receivers.push((site.body, site.occurrence.0, receive, body_sites.structure.root.0));
                        } else if crate::scalar::typecheck::is_module_private_name(&function.name) && !authored.body.unsafe_context
                            && !result.bodies.contains_key(&site.body)
                            && found.is_some_and(|point| target_body(&declarations, caller.cfg, point) == Some(current))
                            && (current != site.body && (
                                    closed_checked_projected_forward(&caller, site.occurrence, current, &declarations, mode, None).is_some()
                                    || composed_indexed.get(&site.body).is_some_and(|plan|
                                        plan.forwarded_checked.contains(&site.occurrence.0)))
                                // A recursive leaf is reached only after a real
                                // producer has entered this relay. It must be
                                // part of the exact exclusive return footprint.
                                || relay_leaves.entry(site.body).or_insert_with(|| checked_relay_leaves(site.body, &caller, mode))
                                    .as_ref().is_some_and(|calls| calls.contains(&site.occurrence.0)))
                        {
                            wrappers.entry(site.body).or_default().insert(site.occurrence.0);
                            if visited.insert(site.body) { pending.push(site.body); }
                        } else { continue 'projected; }
                    }
                }
                if receivers.is_empty() || receivers.iter().any(|(caller, call, receive, _)|
                    result.bodies.get(caller).is_some_and(|body| match receive {
                        ProjectedCheckedUse::Binding(receipt) =>
                            body.projected_checked_receivers.get(call).is_some_and(|previous| previous != receipt),
                        ProjectedCheckedUse::Discard(_) | ProjectedCheckedUse::ImmediateRead(..) =>
                            body.projected_checked_receivers.contains_key(call)
                                || body.projected_checked_discards.contains_key(call)
                                || body.projected_checked_immediate_reads.contains_key(call),
                    }))
                { continue; }
                let index = routes.len();
                for (&wrapper, calls) in &wrappers {
                    dependent_routes.entry(wrapper).or_default().push(index);
                    let claims = wrapper_claims.entry(wrapper).or_default();
                    for &call in calls { *claims.entry(call).or_default() += 1; }
                }
                routes.push(Some((producer, plan, wrappers, receivers, mode)));
            }
            // Each conditional wrapper has one ABI only if all its typed
            // final alternatives are sealed. Removing a partially known
            // route can invalidate dependent wrappers, not unrelated ones.
            let complete = |wrapper: &BodyKey, claims: &BTreeMap<usize, usize>| {
                composed_indexed.get(wrapper).map(|plan| &plan.forwarded_checked).filter(|calls| !calls.is_empty())
                    .or_else(|| relay_leaves.get(wrapper).and_then(Option::as_ref))
                    .map_or_else(|| claims.len() == 1, |expected| claims.keys().eq(expected.iter()))
            };
            let mut unsealed: Vec<_> = wrapper_claims.iter()
                .filter_map(|(wrapper, claims)| (!complete(wrapper, claims)).then_some(*wrapper)).collect();
            while let Some(wrapper) = unsealed.pop() {
                for index in dependent_routes.remove(&wrapper).into_iter().flatten() {
                    let Some((_, _, lost, _, _)) = routes[index].take() else { continue; };
                    for (dependent, calls) in lost {
                        let claims = wrapper_claims.get_mut(&dependent).expect("indexed wrapper claims");
                        for call in calls {
                            let count = claims.get_mut(&call).expect("closed wrapper call claim");
                            *count -= 1;
                            if *count == 0 { claims.remove(&call); }
                        }
                        if !complete(&dependent, claims) { unsealed.push(dependent); }
                    }
                }
            }
            for (producer, plan, wrappers, receivers, mode) in routes.into_iter().flatten() {
                result.bodies.entry(producer).or_default().projected_checked_return = Some(plan.clone());
                for (wrapper, _) in wrappers {
                    // One representative reserves the private output slot;
                    // the tree records every independently sealed use.
                    let body = result.bodies.entry(wrapper).or_default();
                    body.checked_backing_wrapper = wrapper_claims[&wrapper].first_key_value().map(|(&call, _)| call);
                    if let Some(leaves) = relay_leaves.get(&wrapper).and_then(Option::as_ref) {
                        if composed_indexed.get(&wrapper).is_none_or(|plan| plan.forwarded_checked.is_empty()) {
                            body.checked_backing_return_leaves.clone_from(leaves);
                        }
                    }
                }
                for (caller, call, receive, root) in receivers {
                    let body = result.bodies.entry(caller).or_default();
                    install_closed_projected_use(body, call, receive, root, mode);
                }
            }
        }
    };
    let finalize_cohorts = |mut result: ClosedAggregates| -> Result<ClosedAggregates, String> {
        seal_fixed_view_backing(reservations, &module_at, &fixed_view_bodies, &declarations, &mut result)?;
        for (&target, sites) in &fallible_allocating_targets {
            let body = result.bodies.entry(target).or_default();
            body.fallible_allocation_relay = fallible_allocation_relays.contains(&target);
            body.fallible_relay_allocations = fallible_prefixes.get(&target).cloned().unwrap_or_default();
            body.fallible_allocation_leaf = !body.fallible_allocation_relay;
            body.fallible_allocation_payload = fallible_payloads.get(&target).cloned();
            for &(caller, ordinal) in sites {
                result.bodies.entry(caller).or_default().fallible_allocating_calls.insert(ordinal);
            }
        }
        for &(body, ordinal) in &ordinary_fallible_calls {
            result.bodies.entry(body).or_default().ordinary_fallible_allocating_calls.insert(ordinal);
        }
        for &(body, ordinal) in &fallible_choices {
            result.bodies.entry(body).or_default().fallible_allocating_expressions.insert(ordinal);
        }
        for &(body, ordinal) in &ordinary_choices {
            result.bodies.entry(body).or_default().ordinary_fallible_allocating_expressions.insert(ordinal);
        }
        for &(body, ordinal) in &ordinary_inline_roots {
            result.bodies.entry(body).or_default().ordinary_fallible_inline_roots.insert(ordinal);
        }
        install_literal_array_plans(&literal_array_callers, &bodies, &declarations, &mut result);
        for (&target_key, (route, _, callers)) in &guarded_array_cohorts {
            let signed = reservations.target_layout.zip(signed_descriptor_sources.get(&target_key))
                .map(|(layout, element)| (layout, (*element).clone()));
            let target = result.bodies.entry(target_key).or_default();
            target.signed_array_descriptor_result = signed.clone();
            if target.array_descriptor_identity {
                return Err("conflicting guarded owned array producer plan".into());
            }
            match *route {
                GuardedArrayRoute::Fresh(route) => {
                    if target.literal_array.is_some_and(|existing| existing != route) {
                        return Err("conflicting guarded owned array producer plan".into());
                    }
                    target.literal_array = Some(route);
                    target.guarded_array_descriptor_leaf = true;
                }
                GuardedArrayRoute::Projected { .. } => {
                    target.projected_array_return = Some(projected_returns.get(&target_key)
                        .ok_or("missing projected descriptor producer proof")?.clone());
                }
                GuardedArrayRoute::Forward(call) => {
                    if target.literal_array.is_some() { return Err("conflicting guarded owned array relay plan".into()); }
                    target.guarded_array_descriptor_forward = Some(call.0);
                }
                GuardedArrayRoute::Choice(choice) => {
                    if target.literal_array.is_some() { return Err("conflicting guarded owned array producer selection plan".into()); }
                    target.guarded_array_descriptor_producer_choice = Some(choice.0);
                }
            }
            target.array_descriptor_return = true;
            for &(body, call) in callers {
                let caller = result.bodies.entry(body).or_default();
                caller.array_descriptor_calls.insert(call);
                if let Some(receipt) = &signed {
                    caller.signed_array_descriptor_calls.insert(call, receipt.clone());
                }
            }
        }
        for (&(key, root), &(receiver, paths)) in &ordinary_array_receivers {
            let plan = result.bodies.entry(key).or_default();
            match receiver {
                OrdinaryArrayDestination::Declaration(receiver) => {
                    plan.ordinary_array_descriptor_receivers.insert(root, receiver);
                    if let Some(domain) = plan.joined_signed_array_domain(paths) {
                        plan.signed_ordinary_array_descriptor_receivers.insert(root, domain);
                    }
                }
                OrdinaryArrayDestination::Replace { destination, install, declaration } => {
                    plan.widened_join_replacements.insert(destination.0, (root, install, declaration));
                    plan.ordinary_array_descriptor_replacements.insert(destination.0);
                    if let Some(domain) = plan.joined_signed_array_domain(paths) {
                        plan.signed_ordinary_array_descriptor_replacements.insert(destination.0, domain);
                    }
                }
            }
        }
        for &(key, root, paths) in &guarded_array_choices {
            let plan = result.bodies.entry(key).or_default();
            plan.guarded_array_descriptor_choices.insert(root.0);
            if let Some(domain) = plan.joined_signed_array_domain(paths) {
                plan.signed_array_descriptor_choices.insert(root.0, domain);
            }
        }
        if !returned_index_requirements.is_empty() && !reservations.checked_access {
            return Err("returned array index requires the authenticated checked-access helper".into());
        }
        for &(key, body, index) in &returned_index_requirements {
            let source = body.source;
            let receipt = (|| {
                let element = body.sites.structure.checked_types.expressions.get(&index.output)?;
                let target = reservations.target_layout?;
                let address = match index.upper_bound {
                    Some(maximum) if returned_array_index_fits_offset(maximum, element, target) =>
                        ReturnedArrayAddress::Signed(maximum),
                    None if ordinary_value(element)
                        && matches!(target, ScalarTargetLayout::NATIVE64 | ScalarTargetLayout::WASM32) =>
                        ReturnedArrayAddress::PortableDefault,
                    _ => return None,
                };
                Some(ClosedReturnedArrayIndex {
                    place: index.place.0, selector: index.selector.0, owner: index.owner,
                    address, target, element: element.clone(),
                })
            })().ok_or_else(|| format!("returned array index byte offset is not representable in {source:?}"))?;
            let Some(plan) = result.bodies.get_mut(&key).filter(|plan|
                matches!(plan.literal_array, Some(ClosedLiteralArray::Replacement { .. })))
            else { return Err(format!("returned array index requires an exact replacement in {source:?}")); };
            plan.replacement_index_observation = Some(receipt);
        }
        ordinary.seal_array_descriptors(&mut result);
        for &(key, source, output) in &widened_return_requirements {
            if !result.bodies.get(&key).is_some_and(|plan| plan.array_descriptor_return
                && matches!(plan.literal_array, Some(ClosedLiteralArray::FreshLeaf { output: actual, .. })
                    if actual == output.0))
            {
                return Err(format!("widened array return requires a closed exact owning receiver in {source:?}"));
            }
        }
        for &(key, body, _) in &returned_index_requirements {
            let source = body.source;
            if !result.bodies.get(&key).is_some_and(|plan|
                matches!(plan.literal_array, Some(ClosedLiteralArray::Replacement { call, unit, .. })
                    if plan.array_descriptor_calls.contains(&call) && unit.and_then(|unit| unit.other_writer)
                        .is_none_or(|writer| plan.array_descriptor_calls.contains(&writer.call))))
            {
                return Err(format!("returned array index requires a closed returned extent in {source:?}"));
            }
        }

        grouped_owning_extent_calls(&ordinary, &bodies, &declarations, &array_leaves, &array_neighbors, &mut result);
        seal_array_descriptor_identities(&ordinary, &returned_extent_requirements,
            &widened_owning_receives, &declarations, &array_descriptor_identities, &bodies, &mut result);
        for &(key, body, _, call, source, receiver, replace) in &widened_owning_receives {
            let Some(plan) = result.bodies.get_mut(&key).filter(|plan|
                plan.widened_owning_receives.get(&call.0) == Some(&(source, receiver, replace)))
            else {
                return Err(format!("widened array move requires a closed exact owning receiver in {:?}", body.source));
            };
            if let Some(&count) = body.facts.and_then(|facts| facts.fixed_copy_owning_arguments.get(&call.0)) {
                plan.fixed_copy_owning_arguments.insert(call.0, count);
            }
        }
        for &(key, source, call, install, owner) in &widened_owning_roundtrips {
            let Some(plan) = result.bodies.get_mut(&key).filter(|plan|
                plan.array_descriptor_rebinds.get(&call).is_some_and(|(actual, _)| *actual == owner))
            else { return Err(format!("widened array move requires a closed exact owning roundtrip in {source:?}")); };
            plan.widened_owning_roundtrip = Some((call, install, owner));
        }
        seal_borrowed_extent_observers(&ordinary, &borrowed_extent_observers, &borrowed_extent_callers,
            &declarations, &bodies, &mut result, reservations.checked_access);
        for &(key, source, call, owner) in &widened_borrowed_extent_requirements {
            if !result.bodies.get(&key).is_some_and(|plan|
                plan.borrowed_current_widened_extents.get(&call.0) == Some(&owner))
            {
                return Err(format!("widened array borrow requires a closed exact extent reader in {source:?}"));
            }
        }
        for &(key, source) in &borrowed_extent_requirements {
            if !result.bodies.get(&key).is_some_and(|plan| plan.borrowed_extent_observer.is_some()) {
                return Err(format!("core.array_len requires a closed checked borrowed runtime extent in {source:?}"));
            }
        }
        for &(key, source) in &formal_extent_requirements {
            if !result.bodies.get(&key).is_some_and(|plan| plan.array_descriptor_observer.is_some()) {
                return Err(format!("core.array_len requires a closed exact owning formal extent in {source:?}"));
            }
        }
        for (&key, body) in &bodies {
            let Some(facts) = body.facts else { continue };
            if facts.rebound_extent_dependencies.values().any(|calls|
                !result.bodies.get(&key).is_some_and(|plan| calls.iter().all(|call|
                    plan.array_descriptor_rebinds.contains_key(call)))) {
                return Err(format!("core.array_len requires a closed exact rebound array extent in {:?}", body.source));
            }
        }
        for &(key, body, occurrence) in &returned_extent_requirements {
            let source = body.source;
            if result.bodies.get(&key).is_some_and(|plan|
                !plan.array_descriptor_rebinds.is_empty()
                    && plan.replacement_extent_observation == Some(occurrence.0))
            {
                continue;
            }
            let closed = result.bodies.get_mut(&key).filter(|plan|
                matches!(plan.literal_array, Some(ClosedLiteralArray::Replacement { call, unit: None, .. })
                    if plan.array_descriptor_calls.contains(&call)));
            let Some(plan) = closed else {
                return Err(format!("core.array_len requires a closed exact returned array extent in {source:?}"));
            };
            plan.replacement_extent_observation = Some(occurrence.0);
        }
        install_fresh_recursive_recommits(reservations, &module_at, &bodies, &declarations, &mut result)?;
        ordinary.install(&module_at, &mut result)?;
        seal_projected_checked_routes(&mut result);
        Ok(result)
    };
    if outgoing.is_empty() {
        let mut producers = bodies.iter().filter_map(|(&key, body)| {
            if !body.is_monomorphic || key.2.is_some() {
                return None;
            }
            let facts = body.facts?;
            if !facts.checked_producer_authoritative || facts.checked_producer_backing.len() != 2 {
                return None;
            }
            let mut arms = facts.checked_producer_backing.iter();
            let ((first, left), (last, right)) = (arms.next()?, arms.next()?);
            let arms = [*facts.checked_producer_blocks.get(first)?, *facts.checked_producer_blocks.get(last)?];
            let (base, failure) = match (left.proven_allocation(), right.proven_allocation()) {
                (Some(left), Some(right)) if left == right => (left, None),
                (Some(base), None) if *right == CheckedProducerBacking::NoDescriptor => (base, Some(arms[1])),
                (None, Some(base)) if *left == CheckedProducerBacking::NoDescriptor => (base, Some(arms[0])),
                _ => return None,
            };
            let CfgPointKind::Bind { binding } = &body.cfg.points.get(base.0)?.kind else { return None };
            for &(call, ref destination, install) in facts.array_rebinds.values() {
                if destination != binding { continue }
                let (ordinal, _, _) = facts.array_calls.get(&call)?;
                let callee = target_body(&declarations, body.cfg, call)?;
                let callee_facts = bodies.get(&callee)?.facts?;
                let neutral = array_leaves.contains(&callee)
                    || array_neighbors.get(&callee).is_some_and(|dependencies| dependencies.iter().all(|leaf|
                        leaf.2.is_none() && array_leaves.contains(leaf)
                            && bodies.get(leaf).and_then(|body| body.facts).is_some_and(|facts| facts.array_neutral)));
                if callee.2.is_some() || !callee_facts.array_neutral || !neutral
                    || result.bodies.get(&key)?.same_array_rebinds.get(&ordinal.0) != Some(&install.0)
                    || !matches!(&body.cfg.points.get(call.0)?.kind, CfgPointKind::Call {
                        output: 0,
                        target: ResolvedCallTarget::ModuleCallable {
                            concrete: ConcreteCallSelection::Declaration, ..
                        }, ..
                    })
                {
                    return None;
                }
            }
            let receipt = OriginalArrayReceipt {
                origin: base,
                allocation: *facts.allocation_slots.get(&base)?,
            };
            if failure.is_some_and(|arm| {
                !body.sites.boundary.parameters.iter().all(|parameter| ordinary_value(&parameter.ty))
                    || result.bodies.get(&key).and_then(|plan| plan.local_array_failure) != Some(ClosedLocalArrayRelease { receipt, arm })
            })
            {
                return None;
            }
            Some((key, ClosedCheckedBacking { receipt, arms, failure }))
        }).peekable();
        // Build one exact use index for the whole program. Traversing a
        // long private return graph must not rescan every other function
        // for each selected forwarder.
        if producers.peek().is_some() {
            let ordinary_uses;
            let backing_uses = if let Some(uses) = &checked_backing_uses {
                uses
            } else {
                ordinary_uses = CheckedBackingUseCensus::collect(reservations, &module_at, &declarations, initializers.clone())?;
                &ordinary_uses
            };
            let mut routes = Vec::new();
            let mut claims = BTreeMap::<BodyKey, usize>::new();
            'candidate: for (producer, plan) in producers {
                let mut pending = vec![producer];
                let mut seen = BTreeSet::from([producer]);
                let mut forwarders = Vec::new();
                let mut sinks = Vec::new();
                while let Some(body) = pending.pop() {
                    let Some(receivers) = closed_checked_backing_consumers(backing_uses, &bodies, &declarations, body)
                    else { continue 'candidate; };
                    for (next, incoming) in receivers {
                        if !seen.insert(next) { continue 'candidate; }
                        match incoming {
                            CheckedBackingIncoming::Sink(install) => sinks.push((next, install)),
                            CheckedBackingIncoming::Wrapper(ordinal) => {
                                forwarders.push((next, ordinal));
                                pending.push(next);
                            }
                        }
                    }
                }
                if sinks.is_empty() { continue; }
                for &body in &seen { *claims.entry(body).or_default() += 1; }
                routes.push((producer, plan, forwarders, sinks, seen));
            }
            for (producer, plan, forwarders, sinks, seen) in routes {
                // No ABI change for a source shared by competing owners.
                if seen.iter().any(|body| claims.get(body) != Some(&1)) { continue; }
                result.bodies.entry(producer).or_default().checked_backing_producer = Some(plan);
                for (wrapper, ordinal) in forwarders {
                    result.bodies.entry(wrapper).or_default().checked_backing_wrapper = Some(ordinal);
                }
                for (consumer, install) in sinks {
                    let receiver = result.bodies.entry(consumer).or_default();
                    receiver.checked_backing_consumer = Some(install);
                    receiver.checked_backing_optional = plan.failure.is_some();
                }
            }
        }
        return finalize_cohorts(result);
    }

    let mut initializer_uses = Vec::new();
    let mut initializer_escapes = Vec::new();
    for region in initializers {
        let ModuleInitializationDetail::Occurrences(topology) = &region.detail else {
            return Err(format!("cannot close aggregate ownership across initializer in {:?}", region.source));
        };
        initializer_escapes.push((region, &topology.callable_escapes));
        for (storage, uses) in &topology.structure.module_storage_uses {
            *storage_uses.entry(storage).or_default() += uses.len();
        }
        let mut slots = HashMap::new();
        for install in topology.structure.module_storage_installs.values() {
            if let Some(consumer) = install.consumer {
                if slots.insert(consumer, install).is_some() {
                    return Err(format!("ambiguous aggregate initializing consumption in {:?}", region.source));
                }
            }
        }
        for &call in &topology.calls {
            let target = region.call_target(call)
                .ok_or_else(|| topology.missing_call_target(&region.source, call))?;
            let Some(body) = initializer_target(&declarations, target) else { continue };
            if outgoing.contains(&body) && bodies.get(&body).is_some_and(Body::has_mixed_struct_result) {
                return Err(format!("mixed aggregate result requires a local binding in {:?}", region.source));
            }
            let formal = topology.checked_call_signatures.get(&call).and_then(|row| match row.parameters.as_slice() {
                [ty @ ScalarType::Struct(_)] => Some(ty),
                _ => None,
            });
            let argument = match topology.structure.edges.get(&(OccurrenceParent::Expression(call), OccurrenceEdge::CallArgument(0))) {
                Some(OccurrenceNode::Expression(ordinal)) => Some(*ordinal),
                _ => None,
            };
            let input = match (formal, argument) {
                (Some(ty), Some(argument)) if topology.structure.checked_types.expressions.get(&argument) == Some(ty) => {
                    match slots.get(&call) {
                        Some(install) => topology.call_targets.get(&install.producer)
                            .and_then(|producer| initializer_target(&declarations, producer))
                            .filter(|producer| outgoing.contains(producer))
                            .map_or(InitializerInput::Unproved, |producer| InitializerInput::Owned(install, producer)),
                        None if topology.structure.initializer_static_utf8.contains(&argument) => InitializerInput::Plain,
                        None => topology.structure.initializer_immediate.get(&call)
                            .filter(|&&producer| producer == argument)
                            .and_then(|&producer| {
                                let signature = topology.checked_call_signatures.get(&producer)?;
                                let [output] = signature.outputs.outputs.as_slice() else { return None };
                                if output.ty != *ty { return None }
                                let body = initializer_target(&declarations, topology.call_targets.get(&producer)?)?;
                                outgoing.contains(&body).then_some(InitializerInput::Immediate(producer, body))
                            }).unwrap_or(InitializerInput::Unproved),
                    }
                }
                _ => InitializerInput::Unproved,
            };
            initializer_uses.push(InitializerUser {
                region,
                call,
                target: body,
                input,
            });
        }
    }
    let mut initializer_users = BTreeMap::<(BodyKey, usize), Vec<_>>::new();
    let mut initializer_receives = HashMap::new();
    let mut initializer_owned_formals = BTreeSet::new();
    for (index, user) in initializer_uses.iter_mut().enumerate() {
        let receiver = (user.target, 0);
        let origin = match user.input {
            InitializerInput::Owned(install, producer)
                if storage_uses.get(&install.storage) == Some(&1) => Some((install.producer, producer)),
            InitializerInput::Immediate(call, producer) => Some((call, producer)),
            InitializerInput::Owned(..) => {
                user.input = InitializerInput::Unproved;
                None
            }
            InitializerInput::Plain => {
                modes.entry(receiver).or_default().1 = true;
                None
            }
            InitializerInput::Unproved => None,
        };
        if let Some((call, producer)) = origin {
            if initializer_receives.insert((&user.region.source, call), receiver).is_some() {
                return Err(format!("ambiguous aggregate initializing receipt in {:?}", user.region.source));
            }
            initializer_owned_formals.insert(receiver);
            seed_targets.entry(producer).or_default().insert(receiver);
            modes.entry(receiver).or_default();
            input_users.entry(receiver).or_default();
        }
        initializer_users.entry(receiver).or_default().push(index);
    }
    if selected_returns.iter().any(|(key, choice)|
        matches!(choice.use_site, LocalChoiceUse::MixedReturn { .. }) && !outgoing.contains(key))
    {
        return Err("sealed mixed selected return was not grounded by closed factories".into());
    }
    selected_returns.retain(|key, _| outgoing.contains(key));
    let mut local_choices = selected_returns;
    for (&key, choice) in &local_choices {
        for step in &choice.recommits {
            let relay = target_body(&declarations, bodies[&key].cfg, step.point)
                .filter(|relay| identity_relays.get(relay) == Some(&step.slot))
                .ok_or("selected recommit changed its proved relay declaration")?;
            result.bodies.entry(relay).or_default().identity_relay = Some(step.slot);
        }
    }
    let mut local_choice_consumers = BTreeMap::new();
    for (&key, body) in &bodies {
        if outgoing.contains(&key) || body.has_mixed_struct_result() || matches!(body.sites.boundary.root_outputs.as_slice(),
            [output] if matches!(output.ty, ScalarType::Struct(_))) { continue; }
        let Some(choice) = body.local_receipt_choice(|point| {
            let target = target_body(&declarations, body.cfg, point)?;
            identity_relays.get(&target).copied()
        }) else { continue };
        if !choice.all_producers().all(|&leaf| target_body(&declarations, body.cfg, leaf)
            .is_some_and(|target| outgoing.contains(&target)
                && bodies.get(&target).is_some_and(|callee| !callee.has_mixed_struct_result())))
        { continue; }
        for step in &choice.recommits {
            let relay = target_body(&declarations, body.cfg, step.point)
                .ok_or("missing selected recommit relay declaration")?;
            result.bodies.entry(relay).or_default().identity_relay = Some(step.slot);
        }
        local_choices.insert(key, choice);
    }
    for (&key, choice) in &local_choices {
        let primary_receipt = choice.recommits.last().map_or(choice.conditional, |step| step.ordinal);
        let primary = match choice.use_site {
            LocalChoiceUse::Consume { point, ordinal, slot } => Some((point, ordinal, slot, primary_receipt)),
            _ => choice.guarded_primary.map(|consumer| (consumer.point, consumer.ordinal, consumer.slot, primary_receipt)),
        };
        let secondary = choice.sibling_choices.iter().flat_map(|sibling|
            sibling.consumer.into_iter().chain(sibling.alternative_consumer)
                .map(|consumer| (consumer.point, consumer.ordinal, consumer.slot, sibling.conditional)));
        for (point, ordinal, slot, receipt) in primary.into_iter().chain(secondary) {
            let callee = target_body(&declarations, bodies[&key].cfg, point)
                .ok_or("missing local conditional owner consumer")?;
            let mode = modes.get_mut(&(callee, slot)).ok_or("missing local conditional owner input")?;
            mode.0 = true;
            if local_choice_consumers.insert((key, point, ordinal.0), (slot, receipt.0)).is_some() {
                return Err("duplicate local conditional owner consumer".into());
            }
        }
    }
    let mut input_plans = BTreeMap::<BodyKey, BTreeMap<usize, (Option<(CfgPointId, usize)>, bool)>>::new();
    let mut input_calls = BTreeMap::<BodyKey, BTreeMap<usize, ClosedInputArguments>>::new();
    // A single direct transfer needs no join. Up to two terminal transfers may
    // defer receipt retirement, but only an exact opposite-arm pair is valid.
    #[derive(Clone, Copy)]
    struct TerminalInputSite {
        ordinal: usize,
        consumer: CfgPointId,
        moved: CfgPointId,
    }
    enum InputDischarge {
        Direct,
        Terminal(TerminalInputSite),
        Alternatives(Vec<TerminalInputSite>),
    }
    let mut discharged_by_inputs = BTreeMap::<(BodyKey, CfgPointId), InputDischarge>::new();
    let active = |caller, source| {
        let producer = match source {
            Some(InputOrigin::Owner(OwnerSource::Call(producer)) | InputOrigin::Immediate(producer)) => producer,
            _ => return None,
        };
        (recommitted.contains_key(&(caller, producer))
            || target_body(&declarations, bodies[&caller].cfg, producer)
                .is_some_and(|target| outgoing.contains(&target))).then_some(producer)
    };
    let mut demand: Vec<_> = modes.iter().filter_map(|(&formal, mode)| mode.0.then_some(formal)).collect();
    for producer in &outgoing {
        if let Some(targets) = seed_targets.remove(producer) {
            for target in targets {
                let mode = modes.get_mut(&target).expect("indexed owning formal mode");
                if !mode.0 {
                    mode.0 = true;
                    demand.push(target);
                }
            }
        }
    }
    while let Some(formal) = demand.pop() {
        let source = modes[&formal];
        for next in forward_edges.get(&formal).into_iter()
            .chain(conditional_forward_edges.get(&formal).into_iter().flatten())
        {
            let dest = modes.get_mut(next).ok_or_else(|| "missing forwarded formal input use".to_owned())?;
            let combined = (dest.0 || source.0, dest.1 || source.1);
            if *dest != combined {
                *dest = combined;
                demand.push(*next);
            }
        }
    }
    // A body with a conditional formal may also close ordinary local receipts.
    // Hand off its already-owned certificate rather than walking its CFG again.
    for (&(caller, _), origin) in &recommitted {
        if discharged_by_inputs.insert((caller, origin.previous), InputDischarge::Direct).is_some() {
            return Err(format!("aggregate recommit has competing ownership transfers in {:?}", bodies[&caller].source));
        }
    }
    let mut conditional_input_certificates = BTreeMap::new();
    let mut forward_predecessors = BTreeMap::<_, Vec<_>>::new();
    let mut terminal_formals = Vec::new();
    let mut unproved_successor_counts = BTreeMap::new();
    let mut proven_read_views = BTreeSet::new();
    let exhaustive_conditional_formal = |target: &(BodyKey, usize)| {
        conditional_forward_edges.contains_key(target) && bodies.get(&target.0)
            .and_then(|body| body.facts).is_some_and(|facts| facts.owner_endpoints(OwnerSource::Formal(target.1)).next().is_none())
    };
    let mut owned_slots = BTreeMap::<BodyKey, usize>::new();
    for (&(body, _), &(owned, _)) in &modes {
        if owned {
            *owned_slots.entry(body).or_default() += 1;
        }
    }
    let mut multi_input_calls = BTreeMap::<(BodyKey, usize), BodyKey>::new();
    type Endpoint = ((CfgPointId, usize), bool);
    let mut multi_endpoints = BTreeMap::<BodyKey, BTreeMap<usize, [Option<Endpoint>; 2]>>::new();
    for ((callee, slot), users) in input_users {
        let (owned, mixed) = modes[&(callee, slot)];
        if !owned { continue }
        if let Some(index) = initializer_users.get(&(callee, 0)).into_iter().flatten()
            .find(|&&index| slot != 0 || matches!(initializer_uses[index].input, InitializerInput::Unproved))
        {
            return Err(format!("aggregate owning initializer receiver is not supported in {:?}", initializer_uses[*index].region.source));
        }
        let body = bodies.get(&callee).ok_or_else(|| format!("missing owning formal reservation {callee:?}"))?;
        let facts = body.facts.ok_or_else(|| format!("missing owning formal facts {callee:?}"))?;
        let lane_count = owned_slots[&callee];
        let multiple = lane_count > 1;
        if !facts.multi_formal_forward.is_empty()
            && (facts.multi_formal_forward.len() != lane_count || lane_count != facts.formals.len()
                || !forward_edges.get(&(callee, slot)).is_some_and(|&(target, _)| owned_slots.get(&target) == Some(&lane_count)))
        {
            return Err(format!("aggregate direct forwarding requires all of its exact owning lanes in {:?} at slot {slot}", body.source));
        }
        if multiple && (mixed || (facts.multi_formal_forward.is_empty() && forward_edges.contains_key(&(callee, slot)))
            || conditional_forward_edges.contains_key(&(callee, slot))
            || !ordinary_formal_outputs(&body.sites.boundary.root_outputs)
            || !facts.raw_uses.is_empty())
        {
            return Err(format!("aggregate multiple owning inputs require exact terminal or fully forwarded formals in {:?} at slot {slot}", body.source));
        }
        if !body.is_monomorphic || !body.supports_input_result || outgoing.contains(&callee)
            || !facts.formals.contains_key(&slot) || facts.formal_unsupported.contains(&slot) || facts.raw_invalid.is_some() {
            return Err(format!("aggregate owning input has no closed formal in {:?} at slot {slot}", body.source));
        }
        for (point, _, slots) in facts.raw_uses.iter().filter(|(_, owner, _)| *owner == slot) {
            let raw = target_body(&declarations, body.cfg, *point).and_then(|wrapper| bodies.get(&wrapper))
                .filter(|wrapper| wrapper.is_monomorphic).and_then(|wrapper| wrapper.facts);
            let proved = raw.is_some_and(|raw| {
                raw.raw_invalid.is_none() && raw.raw_terminals.len() == 1
                    && raw.raw_terminals.iter().any(|(_, parameters)| parameters == slots)
            });
            if !proved {
                return Err(format!("aggregate owning formal has unproved transient raw route at point {point:?} in {:?}; wrapper raw use {:?}", body.source, raw.and_then(|facts| facts.raw_invalid)));
            }
        }
        let read_owner = ReadSource::Owner(slot);
        if facts.read_active.contains(&read_owner) {
            prove_read_views((callee, read_owner), &bodies, &declarations, &mut proven_read_views)?;
        }
        // The single-formal path may stop on its second candidate. With many
        // formals, index the already-prepared endpoint receipts only once.
        let [first_exit, second_exit] = if multiple {
            multi_endpoints.entry(callee).or_insert_with(|| {
                let mut index = BTreeMap::<_, [Option<Endpoint>; 2]>::new();
                for (&endpoint, receipts) in &facts.endpoints {
                    for (&owner, witness) in &receipts.possible {
                        if let OwnerSource::Formal(slot) = owner {
                            let visits = index.entry(slot).or_default();
                            if let Some(empty) = visits.iter_mut().find(|visit| visit.is_none()) {
                                let valid = witness.as_ref() == facts.formals.get(&slot)
                                    && receipts.always_retains(owner, witness.as_ref());
                                *empty = Some((endpoint, valid));
                            }
                        }
                    }
                }
                index
            }).remove(&slot).unwrap_or_default()
        } else {
            let mut exits = facts.owner_endpoints(OwnerSource::Formal(slot));
            [exits.next(), exits.next()]
        };
        let release = if let Some(&next) = forward_edges.get(&(callee, slot)) {
            if conditional_forward_edges.contains_key(&(callee, slot)) || first_exit.is_some() {
                return Err(format!("aggregate owning formal has both release and transfer in {:?} at slot {slot}", body.source));
            }
            forward_predecessors.entry(next).or_default().push((callee, slot));
            unproved_successor_counts.insert((callee, slot), 1);
            None
        } else if let Some(next) = conditional_forward_edges.get(&(callee, slot)) {
            let unsupported = || format!(
                "aggregate owning formal conditional transfer has no exact release route in {:?} at slot {slot}",
                body.source,
            );
            let exhaustive = first_exit.is_none();
            if mixed || next.iter().any(|target| modes[target] != (true, false)
                    || (!exhaustive && forward_edges.contains_key(target))
                    || (conditional_forward_edges.contains_key(target)
                        && (!exhaustive || !exhaustive_conditional_formal(target))))
                || !facts.raw_uses.is_empty()
                || !ordinary_formal_outputs(&body.sites.boundary.root_outputs)
            {
                return Err(unsupported());
            }
            let endpoint = first_exit;
            if second_exit.is_some() { return Err(unsupported()); }
            let points = &body.cfg.points;
            let certificate = ConditionalInputCertificate::build(
                points, &facts.conditional_input_regions, &facts.conditional_input_barriers,
            );
            let prove_arm = |&(formal, consumer, ordinal, to_slot, moved): &(usize, CfgPointId, usize, usize, CfgPointId)| {
                let target = target_body(&declarations, body.cfg, consumer)?;
                if formal != slot || !next.contains(&(target, to_slot))
                    || certificate.paths[moved.0] != certificate.paths[consumer.0]
                { return None; }
                if exhaustive_conditional_formal(&(target, to_slot)) {
                    // A relay-to-relay edge crosses two independent control
                    // proofs; seal the exact source argument corridor once.
                    let call = points.get(consumer.0)?;
                    let CfgPointKind::Call { argument_points, .. } = &call.kind else { return None };
                    let first = points.get(argument_points.first()?.0)?;
                    let ordinal = OccurrenceOrdinal(ordinal);
                    let signature = body.sites.checked_call_signatures.get(&ordinal)?;
                    let holder = facts.formals.get(&formal)?;
                    let ty = &body.sites.boundary.parameters.get(formal)?.ty;
                    let (exact, argument_slot, exact_move) = exact_owning_call_arguments(
                        points, first, call.scope, body.sites, ordinal, &signature.parameters, holder, ty,
                    )?;
                    if exact.id != consumer || argument_slot != to_slot || exact_move != moved {
                        return None;
                    }
                }
                let (fork, side, boundary) = certificate.consuming_arm(
                    points, points[0].id, consumer, endpoint.map(|((exit, _), _)| exit),
                )?;
                Some((fork, side, boundary))
            };
            let sites = facts.conditional_formal_forwards.iter().map(prove_arm).collect::<Option<Vec<_>>>()
                .ok_or_else(unsupported)?;
            let merges = certificate.merge_all_transfers(sites.into_iter()).ok_or_else(unsupported)?;
            let &(root, gates) = merges.last().ok_or_else(unsupported)?;
            let root_expression = certificate.forks[root].region.expression.0;
            let terminal_transfer = gates == [ReceiptGate::Transferred; 2];
            let plan = result.bodies.entry(callee).or_default();
            let release = match (endpoint, terminal_transfer) {
                (None, true) => {
                    plan.input_exhaustive = Some(root_expression);
                    None
                }
                (Some((endpoint @ (exit, _), false)), false)
                    if matches!(points[exit.0].kind, CfgPointKind::ScopeExit)
                        && facts.endpoints.get(&endpoint).is_some_and(|endpoint| {
                            endpoint.has_conditional_unique_receipt(OwnerSource::Formal(slot))
                                && endpoint.possible.get(&OwnerSource::Formal(slot)).and_then(Option::as_ref) == facts.formals.get(&slot)
                        }) =>
                {
                    let mut guards = BTreeMap::new();
                    for (fork, arms) in merges {
                        if arms[0] == arms[1] { continue; }
                        let resolve = |arm| match arm {
                            ReceiptGate::Guard(child) => guards.get(&child).map(|&guard| ReceiptGate::Guard(guard)),
                            _ => Some(arm),
                        };
                        let arms = [resolve(arms[0]).ok_or_else(unsupported)?, resolve(arms[1]).ok_or_else(unsupported)?];
                        let guard = plan.conditional_guard_count;
                        plan.conditional_guard_count += 1;
                        guards.insert(fork, guard);
                        let expression = certificate.forks[fork].region.expression.0;
                        plan.conditional_inputs.entry(expression).or_default().guards.push((guard, arms));
                    }
                    plan.input_release_guard = Some(*guards.get(&root).ok_or_else(unsupported)?);
                    Some(endpoint)
                }
                _ => return Err(unsupported()),
            };
            conditional_input_certificates.insert(callee, certificate);
            for &target in next {
                forward_predecessors.entry(target).or_default().push((callee, slot));
            }
            unproved_successor_counts.insert((callee, slot), next.len());
            release
        } else {
            let Some((endpoint, always)) = first_exit else {
                return Err(format!("aggregate owning input has no proved formal exit in {:?} at slot {slot}", body.source));
            };
            if !always || second_exit.is_some() {
                return Err(format!("aggregate owning input has ambiguous formal exit in {:?} at slot {slot}", body.source));
            }
            terminal_formals.push((callee, slot));
            Some(endpoint)
        };
        for (caller, consumer, ordinal, moved, origins) in users {
            if multiple {
                let caller_body = &bodies[&caller];
                if caller_body.sites.declared_unsafe_calls.contains(&ordinal)
                    || !matches!(caller_body.cfg.points.get(consumer.0).map(|point| &point.kind),
                        Some(CfgPointKind::Call {
                            target: ResolvedCallTarget::ModuleCallable { concrete: ConcreteCallSelection::Declaration, .. },
                            ..
                        }))
                {
                    return Err(format!("aggregate multiple owning inputs require a checked direct call in {:?}", caller_body.source));
                }
                if multi_input_calls.insert((caller, ordinal), callee).is_some_and(|known| known != callee) {
                    return Err(format!("aggregate multiple owning input has inconsistent direct target in {:?}", bodies[&caller].source));
                }
            }
            if origins.is_empty() && !initializer_owned_formals.contains(&(callee, slot)) {
                continue;
            }
            let action = if let Some(&(owned_slot, receipt)) = local_choice_consumers.get(&(caller, consumer, ordinal)) {
                if slot != owned_slot || mixed {
                    return Err(format!("local conditional owner requires an exact owning formal in {:?}", bodies[&caller].source));
                }
                // This binding transfers its single selected backing to the
                // same proved formal graph as other owning arguments. The
                // worklist below requires a grounded terminal on every route.
                ClosedInput::Transfer(receipt)
            } else { match origins.iter().next().filter(|_| origins.len() == 1) {
                Some(Some(InputOrigin::Plain(_))) => ClosedInput::Plain,
                Some(Some(InputOrigin::Formal(formal))) if matches!(moved, ArgumentProvenance::WholeMove(_))
                    && forward_edges.get(&(caller, *formal)) == Some(&(callee, slot))
                    && modes.get(&(caller, *formal)).is_some_and(|mode| mode.0)
                    && facts.raw_uses.is_empty()
                    && (ordinary_formal_outputs(&body.sites.boundary.root_outputs)
                        || (release.is_some()
                            && checked_scalar_output(&body.sites.boundary.root_outputs)
                            && facts.independent_checked_result
                            && bodies[&caller].facts.is_some_and(|facts| facts.checked_successor_result))) =>
                        ClosedInput::ForwardFormal(*formal),
                Some(Some(InputOrigin::ConditionalFormal(formal))) if matches!(moved, ArgumentProvenance::WholeMove(_))
                    && conditional_forward_edges.get(&(caller, *formal))
                        .is_some_and(|targets| targets.contains(&(callee, slot)))
                    && modes.get(&(caller, *formal)) == Some(&(true, false))
                    && !mixed && (release.is_some() || ((forward_edges.contains_key(&(callee, slot))
                        || exhaustive_conditional_formal(&(callee, slot)))
                        && exhaustive_conditional_formal(&(caller, *formal))))
                    && facts.raw_uses.is_empty() && ordinary_formal_outputs(&body.sites.boundary.root_outputs) =>
                        ClosedInput::ForwardFormalDeferred(*formal),
                Some(Some(InputOrigin::ConditionalFormal(formal))) =>
                    return Err(format!("aggregate owning formal conditional transfer has no exact release route in {:?} at slot {formal}",
                        bodies[&caller].source)),

                Some(source @ Some(InputOrigin::Owner(_))) if matches!(moved, ArgumentProvenance::WholeMove(_)) => {
                    let ArgumentProvenance::WholeMove(move_point) = moved else { unreachable!() };
                    let producer = active(caller, *source).ok_or_else(|| format!("aggregate owning input has unproved emitted incoming use in {:?} at call {ordinal} slot {slot}", bodies[&caller].source))?;
                    let call = bodies[&caller].facts.and_then(|f| f.calls.get(&producer)).ok_or_else(|| "missing owning input source receipt".to_owned())?;
                    let eligible = (release.is_some() && !mixed).then_some(TerminalInputSite {
                        ordinal, consumer, moved: move_point,
                    });
                    match discharged_by_inputs.entry((caller, producer)) {
                        std::collections::btree_map::Entry::Vacant(entry) => {
                            entry.insert(eligible.map_or(InputDischarge::Direct, InputDischarge::Terminal));
                        }
                        std::collections::btree_map::Entry::Occupied(mut entry) => {
                            let discharge = entry.get_mut();
                            match (eligible, discharge) {
                                (Some(site), discharge @ InputDischarge::Terminal(_)) => {
                                    let InputDischarge::Terminal(first) = *discharge else { unreachable!() };
                                    *discharge = InputDischarge::Alternatives(vec![first, site]);
                                }
                                (Some(site), InputDischarge::Alternatives(sites)) => sites.push(site),
                                _ => return Err(format!("aggregate owning input has ambiguous source transfer in {:?} at call {ordinal}", bodies[&caller].source)),
                            }
                        }
                    }
                    ClosedInput::Transfer(call.0)
                }
                Some(source @ Some(InputOrigin::Immediate(producer))) if moved == ArgumentProvenance::Immediate(*producer) => {
                    let caller_body = &bodies[&caller];
                    let facts = caller_body.facts.ok_or_else(|| "missing owning temporary facts".to_owned())?;
                    if active(caller, *source) != Some(*producer) {
                        return Err(format!("aggregate owning input has unproved emitted incoming use in {:?} at call {ordinal} slot {slot}", caller_body.source));
                    }
                    if let Some(exit) = facts.abandoned_temporaries.get(producer) {
                        return Err(format!("aggregate immediate argument has an unproved commit at {exit:?} in {:?}", caller_body.source));
                    }
                    if let Some(crossed) = facts.crossed_temporary_calls.get(producer) {
                        for &point in crossed {
                            let completion = target_body(&declarations, caller_body.cfg, point)
                                .and_then(|callee| bodies.get(&callee))
                                .is_some_and(|callee| callee.is_monomorphic && callee.supports_input_result
                                    && callee.facts.is_some_and(|facts| facts.returning_leaf));
                            if !completion {
                                return Err(format!("aggregate immediate argument crosses an unproved returning call at {point:?} in {:?}", caller_body.source));
                            }
                        }
                    }
                    let call = facts.calls.get(producer).ok_or_else(|| "missing immediate owning input receipt".to_owned())?;
                    if discharged_by_inputs.insert((caller, *producer), InputDischarge::Direct).is_some() {
                        return Err(format!("aggregate owning input has ambiguous source transfer in {:?} at call {ordinal}", caller_body.source));
                    }
                    ClosedInput::Transfer(call.0)
                }
                _ => return Err(format!("aggregate owning input has unproved emitted incoming use in {:?} at call {ordinal} slot {slot}", bodies[&caller].source)),
            }};
            if multiple && !match action {
                ClosedInput::Transfer(_) => true,
                ClosedInput::ForwardFormal(formal) => bodies[&caller].facts.is_some_and(|facts|
                    facts.multi_formal_forward.get(&(consumer, ordinal, slot)) == Some(&formal)
                    && facts.multi_formal_forward.len() == lane_count),
                _ => false,
            } {
                return Err(format!("aggregate multiple owning inputs require distinct exact owner transfers in {:?} at call {ordinal}", bodies[&caller].source));
            }
            match input_calls.entry(caller).or_default().entry(ordinal) {
                std::collections::btree_map::Entry::Vacant(entry) => {
                    entry.insert(ClosedInputArguments::One((slot, action)));
                }
                std::collections::btree_map::Entry::Occupied(mut entry) => {
                    if !entry.get_mut().append((slot, action)) {
                        return Err(format!("aggregate owning input has ambiguous source transfer in {:?} at call {ordinal}", bodies[&caller].source));
                    }
                }
            }
        }
        if input_plans.entry(callee).or_default().insert(slot, (release, mixed)).is_some() {
            return Err(format!("duplicate aggregate owning formal in {:?} at slot {slot}", body.source));
        }
    }
    for ((caller, ordinal), callee) in multi_input_calls {
        let formals = &input_plans[&callee];
        let actions = input_calls.get(&caller).and_then(|calls| calls.get(&ordinal));
        if !actions.is_some_and(|actions| actions.as_slice().iter().map(|(slot, _)| slot).eq(formals.keys())) {
            return Err(format!("aggregate multiple owning inputs have incomplete call proof in {:?} at call {ordinal}", bodies[&caller].source));
        }
        // Each direct call transfers either distinct local receipts or one
        // complete permutation of its caller's original owning formals.
        let slots = actions.expect("exact owning input slots").as_slice();
        let mut authorities = BTreeSet::new();
        let forwards = matches!(slots[0].1, ClosedInput::ForwardFormal(_));
        if !slots.iter().all(|(_, action)| match *action {
            ClosedInput::Transfer(receipt) if !forwards => authorities.insert(receipt),
            ClosedInput::ForwardFormal(formal) if forwards => authorities.insert(formal),
            _ => false,
        }) {
            return Err(format!("aggregate multiple owning inputs share one source receipt in {:?} at call {ordinal}", bodies[&caller].source));
        }
    }
    while let Some(terminal) = terminal_formals.pop() {
        if let Some(predecessors) = forward_predecessors.remove(&terminal) {
            for predecessor in predecessors {
                let count = unproved_successor_counts.get_mut(&predecessor).expect("indexed owning formal predecessor");
                *count -= 1;
                if *count == 0 {
                    unproved_successor_counts.remove(&predecessor);
                    terminal_formals.push(predecessor);
                }
            }
        }
    }
    if !unproved_successor_counts.is_empty() || !forward_predecessors.is_empty() {
        return Err("aggregate owning formal transfer does not reach a proved release".into());
    }
    let is_closed_symbol = |source: &SourceIdentity, span| {
        declarations
            .get(&(source, span))
            .is_some_and(|&(module, item)| {
                let range = (module, item, None)..=(module, item, Some(usize::MAX));
                outgoing.range(range.clone()).next().is_some() || input_plans.range(range).next().is_some()
            })
    };
    for (region, escapes) in initializer_escapes {
        if escapes.iter().any(|declaration| is_closed_symbol(&declaration.source, declaration.range)) {
            return Err(format!("aggregate owning callable is used as initializer value in {:?}", region.source));
        }
    }
    let mut guarded_initializer = None;
    let mut initializer_plans = HashMap::<SourceIdentity, ClosedInitializer>::new();
    let mut initializer_producers = BTreeSet::new();
    for user in &initializer_uses {
        let target @ (module, item, _) = user.target;
        let range = (module, item, None)..=(module, item, Some(usize::MAX));
        if outgoing.range(range.clone()).next().is_none() && input_plans.range(range).next().is_none() {
            continue;
        }
        let receive = initializer_receives.get(&(&user.region.source, user.call))
            .and_then(|(body, slot)| input_plans.get(body).filter(|plan| plan.len() == 1)?.get(slot))
            .and_then(|plan| plan.0);
        let consume = input_plans.get(&target).filter(|plan| plan.len() == 1).and_then(|plan| plan.get(&0))
            .and_then(|plan| plan.0.map(|(exit, _)| (exit, plan.1)))
            .filter(|_| initializer_owned_formals.contains(&(target, 0))
                && !matches!(user.input, InitializerInput::Unproved)
                && bodies.get(&target).is_some_and(|body| body.sites.boundary.root_outputs.iter()
                    .all(|output| ordinary_value(&output.ty) || output.ty == ScalarType::Unit)));
        if receive.is_none() && consume.is_none() {
            return Err(format!("aggregate owning initializer receiver is not supported in {:?}", user.region.source));
        }
        guarded_initializer.get_or_insert(user.region);
        if consume.is_some() {
            let plan = initializer_plans.entry(user.region.source.clone()).or_default();
            let input = match user.input {
                InitializerInput::Owned(install, producer) => {
                    initializer_producers.insert(producer);
                    if plan.installs.insert(install.storage.range, install.producer.0).is_some() {
                        return Err(format!("duplicate closed initializer destination in {:?}", user.region.source));
                    }
                    ClosedInitializerInput::Consume(install.producer.0)
                }
                InitializerInput::Immediate(call, producer) => {
                    initializer_producers.insert(producer);
                    if plan.immediate.insert(call.0, user.call.0).is_some() {
                        return Err(format!("duplicate closed initializer immediate producer in {:?}", user.region.source));
                    }
                    ClosedInitializerInput::Immediate(call.0)
                }
                InitializerInput::Plain => ClosedInitializerInput::Plain,
                InitializerInput::Unproved => unreachable!("validated initializer input"),
            };
            if plan.inputs.insert(user.call.0, input).is_some() {
                return Err(format!("duplicate closed initializer input in {:?}", user.region.source));
            }
        }
    }

    for (&key, body) in &bodies {

        if body
            .sites
            .callable_escapes
            .iter()
            .any(|decl| is_closed_symbol(&decl.source, decl.range))
        {
            return Err(format!(
                "aggregate owning callable is used as a value in {:?}",
                body.source
            ));
        }
        let Some(facts) = body.facts else { continue };
        for &point in &facts.mixed_result_calls {
            if !facts.mixed_result_bindings.contains(&point)
                && target_body(&declarations, body.cfg, point).is_some_and(|target| outgoing.contains(&target))
            {
                return Err(format!("mixed aggregate result requires a matching local binding in {:?}", body.source));
            }
        }
        for (&call, &point) in &facts.unproved_receipt_loans {
            if recommitted.contains_key(&(key, call)) || target_body(&declarations, body.cfg, call).is_some_and(|target| outgoing.contains(&target)) {
                return Err(format!("aggregate owning receipt has an unproved checked loan in {:?} at point {point:?}", body.source));
            }
        }
        let returning = outgoing.contains(&key);
        let return_route = if returning {
            if !body.is_monomorphic {
                return Err(format!(
                    "aggregate owning generic reservation is not closed in {:?}",
                    body.source
                ));
            }
            let route = if multi_producers.contains_key(&key) {
                ClosedReturn::MultipleAllocations
            } else if multi_forwarders.contains_key(&key) {
                ClosedReturn::MultipleForward
            } else if let Some(LocalChoiceUse::Return { call, output }) = local_choices.get(&key).map(|choice| choice.use_site) {
                ClosedReturn::Recommit { call: call.0, output: output.0 }
            } else if let Some(shape) = structured_returns.get(&key) {
                if !shape.complete || !shape.has_owning_leaf() || shape.leaves.iter().any(|&leaf| {
                    target_body(&declarations, body.cfg, leaf).is_none_or(|target|
                        !outgoing.contains(&target) || bodies.get(&target).is_none_or(Body::has_mixed_struct_result))
                }) {
                    return Err(format!("structured aggregate return is not closed on every result path in {:?}", body.source));
                }
                ClosedReturn::Structured { output: shape.output.0 }
            } else if let Some(sealed) = body.mixed_result_lanes().and_then(|lanes| facts.sealed_mixed_owner(body.cfg, lanes)) {
                sealed.return_route()
            } else {
                let mut values = body.return_owners();
                let Some(Some(owner)) = values.next() else {
                    return Err(format!(
                        "aggregate return owner is not established in {:?}",
                        body.source
                    ));
                };
                if values.any(|candidate| candidate != Some(owner)) {
                    return Err(format!("aggregate return owner has conflicting paths in {:?}", body.source));
                } else {
                    match owner {
                        OwnerSource::CallOutput(..) => {
                            return Err(format!("forwarding a multiple owning result is not closed in {:?}", body.source));
                        }
                        OwnerSource::Formal(_) => {
                            return Err(format!("return of moved formal is not closed in {:?}", body.source));
                        }
                        OwnerSource::Allocation(point) => {
                            if body.has_mixed_struct_result() {
                                return Err(format!("mixed aggregate return has no sealed local owner in {:?}", body.source));
                            }
                            let &(block, item) = facts.allocation_slots.get(&point).ok_or_else(|| {
                                format!("missing aggregate allocation binding in {:?}", body.source)
                            })?;
                            ClosedReturn::Allocation { block, item }
                        }
                        OwnerSource::Call(point) if recommitted.contains_key(&(key, point)) => {
                            let (call, output) = body.recommitted_root_output(point).ok_or_else(|| {
                                format!("recommitted aggregate return has no exact root binding in {:?}", body.source)
                            })?;
                            ClosedReturn::Recommit { call: call.0, output: output.0 }
                        }
                        OwnerSource::Call(point) => {
                            let target_mixed = target_body(&declarations, body.cfg, point)
                                .and_then(|target| bodies.get(&target)).is_some_and(Body::has_mixed_struct_result);
                            if (body.has_mixed_struct_result() || target_mixed)
                                && !(target_mixed && body.has_mixed_struct_result() && facts.mixed_forward == Some(point))
                            {
                                return Err(format!("forwarding a mixed aggregate result is not closed in {:?}", body.source));
                            }
                            let call = *facts.calls.get(&point).ok_or_else(|| {
                                format!(
                                    "missing aggregate forwarding occurrence in {:?}",
                                    body.source
                                )
                            })?;
                            if !body.has_mixed_struct_result() && !target_mixed {
                                let root = body.sites.structure.root;
                                let mut outputs = body.sites.structure.blocks[root.0].final_outputs();
                                let output = outputs.next().filter(|output| output.output == 0 && outputs.next().is_none())
                                    .ok_or_else(|| format!("aggregate forwarding has no single root output in {:?}", body.source))?;
                                if output.expression == call {
                                    ClosedReturn::Forward { call }
                                } else if body.named_terminal_producer(root, output.expression,
                                    &BTreeMap::from([(call.0, point)]), &body.sites.boundary.root_outputs[0].ty) == Some(point)
                                {
                                    ClosedReturn::NamedRoot { call: call.0, output: output.expression.0 }
                                } else {
                                    return Err(format!("aggregate forwarding has no exact root binding in {:?}", body.source));
                                }
                            } else {
                                ClosedReturn::Forward { call }
                            }
                        }
                    }
                }
            };
            Some(route)
        } else {
            None
        };
        let mut plan = result.bodies.remove(&key).unwrap_or_default();
        plan.returning = return_route;
        if let Some(lanes) = multi_producers.get(&key) {
            plan.multi_returns.clone_from(*lanes);
        }
        if let Some(&(call, lanes)) = multi_forwarders.get(&key) {
            let &(ordinal, _) = facts.multi_selected_calls.get(&call)
                .ok_or("closed multi-output relay missing its selected call")?;
            plan.multi_forward = Some((ordinal.0, lanes.clone()));
        }
        if matches!(return_route, Some(ClosedReturn::Structured { .. })) {
            plan.structured_result_binding = structured_returns[&key].binding
                .map(|(block, item, conditional)| (block.0, item, conditional.0));
            plan.local_result_arms.extend(structured_returns[&key].local.iter()
                .map(|(block, (item, output))| (*block, (*item, output.0))));
        }
        if return_route == Some(ClosedReturn::MixedBranch) {
            plan.mixed_branch_return = facts.mixed_branch_return.clone();
        }
        plan.input_calls = input_calls.remove(&key).unwrap_or_default();
        if let Some(inputs) = input_plans.get(&key) {
            for (&slot, &(release, mixed)) in inputs {
                plan.inputs.insert(slot, mixed);
                if let Some((exit, block)) = release {
                    plan.input_releases.entry(exit).or_default().push(slot);
                    if plan.scope_exits.insert(block, exit).is_some_and(|old| old != exit) {
                        return Err(format!("aggregate owning formals disagree on exact scope exit in {:?}", body.source));
                    }
                }
            }
        }
        // Index observed endpoints once. Looking up every owner by scanning all
        // scopes would make a chain of otherwise linear certificates quadratic.
        let mut call_endpoints = BTreeMap::<_, Vec<_>>::new();
        let unsupported_multi = || format!("multiple owning outputs require an exact full local binding and lexical cleanup in {:?}", body.source);
        let mut lane_exits = BTreeMap::new();
        if !facts.calls.is_empty() || !facts.multi_selected_calls.is_empty() {
            for (&endpoint, receipts) in &facts.endpoints {
                for (&owner, witness) in &receipts.possible {
                    match owner {
                        OwnerSource::Call(point) => call_endpoints.entry(point).or_default()
                            .push((endpoint, receipts.always_retains(owner, witness.as_ref()))),
                        OwnerSource::CallOutput(call, lane) => {
                            if lane_exits.insert((call, lane), (endpoint, witness.as_ref(),
                                receipts.always_retains(owner, witness.as_ref()))).is_some()
                            { return Err(unsupported_multi()); }
                        }
                        _ => {}
                    }
                }
            }
        }
        let mut multi_at_exit = BTreeMap::<(CfgPointId, usize), Vec<(CfgPointId, usize, usize)>>::new();
        if !facts.multi_result_calls.is_empty() {
            for &point in &facts.multi_result_calls {
                let Some(target) = target_body(&declarations, body.cfg, point) else { continue };
                let Some(target_width) = multi_producers.get(&target).map(|lanes| lanes.len())
                    .or_else(|| multi_forwarders.get(&target).map(|(_, lanes)| lanes.len()))
                    else { continue };
                let &(call, width) = facts.multi_selected_calls.get(&point).ok_or_else(unsupported_multi)?;
                let receivers = facts.multi_result_bindings.get(&point).ok_or_else(unsupported_multi)?;
                if width != target_width || receivers.is_empty() || receivers.len() > width || !facts.unsupported.is_empty()
                    || !body.is_monomorphic
                {
                    return Err(unsupported_multi());
                }
                if multi_forwarders.get(&key).is_some_and(|(forwarded, _)| *forwarded == point) {
                    if width != receivers.len() {
                        return Err(unsupported_multi());
                    }
                    // The exact complete return proof spent these receipts,
                    // so nothing from this call is scheduled for release here.
                } else {
                    for (lane, receiver) in receivers.iter().enumerate() {
                        let (endpoint, witness, always) = lane_exits.remove(&(point, lane)).ok_or_else(unsupported_multi)?;
                        if !always || witness != Some(receiver) {
                            return Err(unsupported_multi());
                        }
                        multi_at_exit.entry(endpoint).or_default().push((point, lane, call.0));
                    }
                }
                plan.multi_receives.insert(call.0, ClosedMultiReceive {
                    width,
                    retained: receivers.iter().map(|receiver| receiver.declaration_span).collect(),
                });
            }
            if !lane_exits.is_empty() { return Err(unsupported_multi()); }
        }
        let mut conditional_certificate = conditional_input_certificates.remove(&key);
        let mut shared_conditional_guards = plan.conditional_inputs.iter().flat_map(|(&expression, inputs)| {
            inputs.guards.iter().map(move |&(guard, arms)| ((expression, arms), guard))
        }).collect::<BTreeMap<_, _>>();
        let mut shared_transfer_coverage = BTreeMap::new();
        let local_choice = local_choices.get(&key);
        let mut local_sibling_arms = HashMap::new();
        let orders_by_birth = local_choice.is_some_and(|choice| !choice.sibling_calls.is_empty() || !choice.sibling_choices.is_empty())
            || recommitted.range((key, CfgPointId(0))..=(key, CfgPointId(usize::MAX))).next().is_some();
        let mut ranked_releases = BTreeMap::<CfgPointId, BTreeMap<CfgPointId, ClosedOwnerRelease>>::new();
        let mut record_release = |plan: &mut ClosedBody, exit, birth, release| {
            if orders_by_birth {
                if ranked_releases.entry(exit).or_default().insert(birth, release).is_some() {
                    return Err(format!("aggregate release has conflicting original receipts in {:?}", body.source));
                }
            } else {
                plan.releases.entry(exit).or_default().push(release);
            }
            Ok(())
        };
        if let Some(choice) = local_choice {
            plan.local_choice_arms.push((choice.conditional.0, choice.leaves.len()));
            if !plan.inputs.is_empty() {
                return Err(format!("local conditional owner overlaps an owning formal in {:?}", body.source));
            }
            if let Some(item) = choice.item {
                plan.local_choice_bindings.insert((choice.block.0, item), choice.conditional.0);
            } else if let LocalChoiceUse::Consume { ordinal, .. } = choice.use_site {
                plan.local_choice_immediate = Some((ordinal.0, choice.conditional.0));
            } else {
                return Err("local conditional temporary has no consumer".into());
            }
            for sibling in &choice.sibling_choices {
                for &leaf in &sibling.leaves {
                    if local_sibling_arms.insert(leaf, sibling.conditional).is_some() {
                        return Err("duplicate selected sibling arm".into());
                    }
                }
                plan.local_choice_arms.push((sibling.conditional.0, sibling.leaves.len()));
                plan.local_choice_bindings.insert((choice.block.0, sibling.item), sibling.conditional.0);
                let release_guard = if let Some(alternative) = sibling.alternative_consumer {
                    let first = sibling.consumer.ok_or("missing first exhaustive selected transfer")?;
                    let condition = first.retained_unless.ok_or("missing exhaustive selected conditional")?;
                    if alternative.retained_unless != Some(condition) { return Err("mismatched exhaustive selected arms".into()); }
                    for consumer in [first, alternative] {
                        if plan.deferred_call_inputs.insert(consumer.ordinal.0, sibling.conditional.0).is_some() {
                            return Err("duplicate exhaustive selected transfer".into());
                        }
                    }
                    plan.conditional_inputs.entry(condition.0).or_default()
                        .consumed_on_both_arms.push(sibling.conditional.0);
                    None
                } else {
                    plan.selected_receipt_release(sibling.conditional, sibling.consumer)?
                };
                if let Some(guard) = release_guard {
                    plan.scope_exits.insert(choice.block.0, choice.exit);
                    record_release(&mut plan, choice.exit, sibling.join,
                        ClosedOwnerRelease { receipt: sibling.conditional.0, output_lane: None, guard })?;
                }
            }
            let mut receipt = choice.conditional;
            for step in &choice.recommits {
                if plan.recommits.insert(step.ordinal.0, receipt.0).is_some() {
                    return Err("duplicate local conditional recommit".into());
                }
                receipt = step.ordinal;
            }
            if let LocalChoiceUse::Observe(exit) = choice.use_site {
                plan.scope_exits.insert(choice.block.0, exit);
                let guard = plan.selected_receipt_release(receipt, choice.guarded_primary)?
                    .ok_or("observed primary receipt has no lexical release path")?;
                record_release(&mut plan, exit, choice.joined_birth, ClosedOwnerRelease { receipt: receipt.0, output_lane: None, guard })?;
            }
        }
        for (&point, &call) in &facts.calls {
            let previous = recommitted.get(&(key, point));
            if let Some(origin) = previous {
                if plan.recommits.insert(call.0, facts.calls[&origin.previous].0).is_some() {
                    return Err("ordinary and selected recommits overlap".into());
                }
            } else if !target_body(&declarations, body.cfg, point)
                .is_some_and(|target| outgoing.contains(&target))
            {
                continue;
            }
            if matches!(return_route, Some(ClosedReturn::Forward { call: forwarded }) if call == forwarded)
            {
                plan.calls.insert(call.0, ClosedCall::Forward);
                continue;
            }
            let owner = OwnerSource::Call(point);
            let mut endpoints = call_endpoints.get(&point).into_iter().flatten().copied();
            let selected_arm = local_choice.filter(|choice| choice.leaves.contains(&point))
                .map(|choice| choice.conditional).or_else(|| local_sibling_arms.get(&point).copied());
            if let Some(conditional) = selected_arm {
                if previous.is_some() || discharged_by_inputs.contains_key(&(key, point)) || endpoints.next().is_some() {
                    return Err(format!("local conditional aggregate has competing owner routes in {:?}", body.source));
                }
                plan.calls.insert(call.0, ClosedCall::LocalChoiceArm(conditional.0));
                continue;
            }
            if matches!(return_route, Some(ClosedReturn::Structured { .. }))
                && structured_returns[&key].leaves.contains(&point)
            {
                if previous.is_some() || discharged_by_inputs.contains_key(&(key, point)) || endpoints.next().is_some() {
                    return Err(format!("structured aggregate result has competing owner routes in {:?}", body.source));
                }
                if let Some(&(block, output)) = structured_returns[&key].named.get(&point) {
                    plan.named_result_arms.insert(block.0, (output.0, call.0));
                    plan.calls.insert(call.0, ClosedCall::Receive);
                } else {
                    plan.calls.insert(call.0, ClosedCall::ResultArm);
                }
                continue;
            }

            if matches!(return_route, Some(ClosedReturn::NamedRoot { call: returned, .. }) if returned == call.0) {
                if previous.is_some() || discharged_by_inputs.contains_key(&(key, point)) || endpoints.next().is_some() {
                    return Err(format!("named root aggregate result has competing ownership routes in {:?}", body.source));
                }
                plan.calls.insert(call.0, ClosedCall::Receive);
                continue;
            }

            if matches!(return_route, Some(ClosedReturn::Recommit { call: returned, .. }
                | ClosedReturn::MixedSelected { call: returned, .. }) if returned == call.0) {
                if previous.is_none() || discharged_by_inputs.contains_key(&(key, point)) || endpoints.next().is_some() {
                    return Err(format!("recommitted aggregate return has competing ownership routes in {:?}", body.source));
                }
                continue;
            }

            let is_sibling = local_choice.is_some_and(|choice| choice.sibling_calls.binary_search(&point).is_ok());
            if let Some(discharge) = discharged_by_inputs.get(&(key, point)) {
                let consumed = match discharge {
                    InputDischarge::Direct => &[][..],
                    InputDischarge::Terminal(site) => std::slice::from_ref(site),
                    InputDischarge::Alternatives(sites) => sites.as_slice(),
                };
                if is_sibling {
                    return Err("selected sibling receipt must remain with its lexical binding".into());
                }
                let endpoint = endpoints.next();
                if endpoint.is_some() || consumed.len() > 1 {
                    let ordinary_producer = target_body(&declarations, body.cfg, point)
                        .and_then(|target| bodies.get(&target))
                        .is_some_and(|producer| !producer.has_mixed_struct_result());
                    let points = &body.cfg.points;
                    let certificate = conditional_certificate.get_or_insert_with(|| {
                        ConditionalInputCertificate::build(points, &facts.conditional_input_regions, &facts.conditional_input_barriers)
                    });
                    let uncovered = || format!(
                        "aggregate input transfer does not cover every owning path in {:?}", body.source
                    );
                    if returning || !ordinary_producer || endpoints.next().is_some() {
                        return Err(uncovered());
                    }
                    if consumed.is_empty() { return Err(uncovered()); }
                    let exit_point = endpoint.map(|((exit, _), _)| exit);
                    let install = if points[point.0].scope == points[0].scope {
                        None // Retain the existing root receipt routes.
                    } else {
                        Some(facts.direct_receipt_bindings.get(&point).ok_or_else(uncovered)?)
                    };
                    let classify = |candidate: TerminalInputSite| {
                        let site = certificate.consuming_arm(points, point, candidate.consumer, exit_point)?;
                        if let Some((install, binding)) = install {
                            let branch = certificate.forks[site.2].region.branch;
                            let moved = candidate.moved;
                            if *install <= point || *install >= branch || *install >= moved
                                || points[install.0].scope != points[point.0].scope
                                || certificate.paths[install.0] != certificate.paths[point.0]
                                || !matches!(&points[moved.0].kind, CfgPointKind::Move { owner, .. } if owner == binding)
                            {
                                return None;
                            }
                        }
                        Some(site)
                    };
                    let mut sites = consumed.iter().copied().map(classify).collect::<Option<Vec<_>>>().ok_or_else(uncovered)?;
                    sites.sort_unstable();
                    let (expression, gate) = if let Some(&coverage) = shared_transfer_coverage.get(&sites) {
                        coverage
                    } else {
                        let merges = certificate.merge_all_transfers(sites.iter().copied()).ok_or_else(uncovered)?;
                        let mut merge_guards = BTreeMap::new();
                        let mut final_gate = None;
                        for (fork, arms) in merges {
                            let expression = certificate.forks[fork].region.expression.0;
                            let arms = arms.map(|gate| match gate {
                                ReceiptGate::Guard(child) => ReceiptGate::Guard(merge_guards[&child]),
                                constant => constant,
                            });
                            let gate = if arms[0] == arms[1] {
                                arms[0]
                            } else {
                                let guard = *shared_conditional_guards.entry((expression, arms)).or_insert_with(|| {
                                    let guard = plan.conditional_guard_count;
                                    plan.conditional_guard_count += 1;
                                    plan.conditional_inputs.entry(expression).or_default().guards.push((guard, arms));
                                    guard
                                });
                                ReceiptGate::Guard(guard)
                            };
                            if let ReceiptGate::Guard(guard) = gate {
                                merge_guards.insert(fork, guard);
                            }
                            if fork == sites[0].2 {
                                final_gate = Some((expression, gate));
                            }
                        }
                        let coverage = final_gate.ok_or_else(uncovered)?;
                        shared_transfer_coverage.insert(sites, coverage);
                        coverage
                    };
                    match (endpoint, gate) {
                        (Some((endpoint @ (exit, block), false)), ReceiptGate::Guard(guard))
                            if facts.endpoints.get(&endpoint)
                                .is_some_and(|endpoint| endpoint.has_conditional_unique_receipt(owner)
                                    && install.is_none_or(|(_, binding)|
                                        endpoint.possible.get(&owner).and_then(Option::as_ref) == Some(binding))) =>
                        {
                            if plan.scope_exits.insert(block, exit).is_some_and(|old| old != exit) {
                                return Err(format!("aggregate release has conflicting scope exits in {:?}", body.source));
                            }
                            let birth = previous.map_or(point, |origin| origin.birth);
                            record_release(&mut plan, exit, birth, ClosedOwnerRelease { receipt: call.0, output_lane: None, guard: Some(guard) })?;
                        }
                        (None, ReceiptGate::Transferred) => {
                            plan.conditional_inputs.entry(expression).or_default().consumed_on_both_arms.push(call.0);
                        }
                        _ => return Err(uncovered()),
                    }
                    for terminal in consumed {
                        if plan.deferred_call_inputs.insert(terminal.ordinal, call.0).is_some_and(|old| old != call.0) {
                            return Err(uncovered());
                        }
                    }
                }
                if previous.is_none() { plan.calls.insert(call.0, ClosedCall::Receive); }
                continue;
            }
            let Some(((exit, block), always)) = endpoints.next() else {
                return Err(format!(
                    "aggregate owning call has no proved endpoint in {:?}",
                    body.source
                ));
            };
            if !always || endpoints.next().is_some() {
                return Err(format!(
                    "aggregate owning call has ambiguous endpoint in {:?}",
                    body.source
                ));
            }
            if let Some(choice) = local_choice.filter(|_| is_sibling) {
                let proved = facts.direct_receipt_bindings.get(&point).is_some_and(|(_, binding)|
                    facts.endpoints.get(&(exit, block)).is_some_and(|receipts| receipts.always_retains(owner, Some(binding))));
                if !proved || block != choice.block.0 || body.cfg.points[exit.0].scope != body.cfg.points[point.0].scope {
                    return Err("selected sibling receipt changed its proved lexical endpoint".into());
                }
            }
            if previous.is_none() { plan.calls.insert(call.0, ClosedCall::Receive); }
            if plan.scope_exits.insert(block, exit).is_some_and(|old| old != exit) {
                return Err(format!("aggregate release has conflicting scope exits in {:?}", body.source));
            }
            let birth = previous.map_or(point, |origin| origin.birth);
            record_release(&mut plan, exit, birth, ClosedOwnerRelease { receipt: call.0, output_lane: None, guard: None })?;
        }
        for ((exit, block), mut lanes) in multi_at_exit {
            if plan.releases.contains_key(&exit) || ranked_releases.contains_key(&exit)
                || plan.input_releases.contains_key(&exit) || plan.scope_exits.insert(block, exit).is_some_and(|old| old != exit)
            {
                return Err(format!("multiple owning outputs overlap a different release cohort in {:?}", body.source));
            }
            lanes.sort_unstable();
            plan.releases.insert(exit, lanes.into_iter().map(|(_, lane, receipt)|
                ClosedOwnerRelease { receipt, output_lane: Some(lane), guard: None }).collect());
        }
        plan.releases.extend(ranked_releases.into_iter().map(|(exit, releases)|
            (exit, releases.into_values().collect())));
        if (returning || !plan.calls.is_empty() || !plan.recommits.is_empty() || !plan.inputs.is_empty() || !plan.input_calls.is_empty()) && !body.is_monomorphic {
            return Err(format!("aggregate ownership in generic reservation {key:?} is not closed in {:?}", body.source));
        }
        if (returning || !plan.calls.is_empty() || !plan.recommits.is_empty() || !plan.inputs.is_empty() || !plan.input_calls.is_empty()) && !facts.unsupported.is_empty() {
            return Err(format!(
                "aggregate transfer has unsupported use in {:?} at point {:?}",
                body.source,
                facts.unsupported.first()
            ));
        }
        if returning || !plan.calls.is_empty() || !plan.recommits.is_empty() || !plan.inputs.is_empty() || !plan.input_calls.is_empty()
            || !plan.multi_receives.is_empty() || plan.identity_relay.is_some() || !plan.same_array_rebinds.is_empty() || !plan.fresh_array_recommits.is_empty() || plan.scalar_descriptor_assignment.is_some()
            || plan.checked_backing_wrapper.is_some()
        {
            result.bodies.insert(key, plan);
        }
    }
    if let Some(region) = guarded_initializer {
        if initializer_producers.iter().any(|producer| result.bodies.get(producer).is_none_or(|body| body.returning.is_none())) {
            return Err(format!("aggregate owning initializer receiver is not supported in {:?}", region.source));
        }
        result.initializers = initializer_plans;
    }
    finalize_cohorts(result)
}

#[derive(Default)]
pub(in crate::scalar) struct PrivateRuntimeReadPlans {
    bodies: BTreeMap<BodyKey, PrivateRuntimeReadPlan>,
    pub(in crate::scalar) projected: BTreeMap<BodyKey, crate::scalar::control::ClosedProjectedOwner>,
    pub(in crate::scalar) generic_writers: BTreeMap<BodyKey, Vec<Vec<ScalarType>>>,
    // These requests defer a template's receiver obligations to each real
    // chosen instance. They are never used to emit or authorize a template.
    pub(in crate::scalar) generic_tree_receivers: BTreeMap<BodyKey, Vec<Vec<ScalarType>>>,
    pub(in crate::scalar) generic_tree_producers: BTreeSet<(BodyKey, usize)>,
    pub(in crate::scalar) module_tree_aliases: HashMap<SourceSpan, Vec<SourceSpan>>,
}

pub(in crate::scalar) type ConcreteTreeProductions =
    BTreeMap<BodyKey, Vec<(Vec<ScalarType>, crate::scalar::control::ClosedProjectedOwner)>>;

#[derive(Default)]
struct PrivateRuntimeReadPlan {
    formal: Option<ByteSpan>,
    forward: Option<usize>,
    exclusive_relay: bool,
    accesses: HashSet<usize>,
    copy_fields: HashMap<usize, (usize, ScalarStructFieldId)>,
    copy_writes: HashMap<usize, (usize, ScalarStructFieldId)>,
    copy_child_store: bool,
    copy_borrows: HashMap<usize, (usize, ScalarStructFieldId)>,
    writes: HashSet<usize>,
    calls: HashMap<usize, PrivateRuntimePairCall>,
    relay_target: Option<BodyKey>,
    owners: HashSet<ByteSpan>,
    retained_array_failure: Option<ClosedLocalArrayRelease>,
}

fn retained_failure_cone(
    points: &[ReferenceFlowPoint], origin: CfgPointId, endpoint: CfgPointId,
) -> Option<Vec<bool>> {
    let mut predecessors = vec![false; endpoint.0 + 1];
    predecessors[endpoint.0] = true;
    for point in points.get(..=endpoint.0)?.iter().rev().skip(1) {
        if point.successors.iter().any(|successor| *successor <= point.id) { return None; }
        predecessors[point.id.0] = point.successors.iter().any(|successor|
            predecessors.get(successor.0) == Some(&true));
    }
    let reaches_endpoint = |point: CfgPointId| predecessors.get(point.0) == Some(&true);
    if !reaches_endpoint(origin) { return None; }

    // Reject any alternate entry path which has not executed the allocation.
    let mut bypass = vec![false; predecessors.len()];
    bypass[0] = true;
    for point in points.get(..=endpoint.0)? {
        if point.id == origin || !reaches_endpoint(point.id) || !bypass[point.id.0] { continue; }
        for successor in &point.successors {
            if reaches_endpoint(*successor) { bypass[successor.0] = true; }
        }
    }
    (!bypass[endpoint.0]).then_some(predecessors)

}

fn retained_owner_scalar_projection(
    points: &[ReferenceFlowPoint], projection: &ReferenceFlowPoint, borrower_calls: &HashSet<CfgPointId>,
    owners: &HashMap<CfgPointId, CfgPointId>,
) -> bool {
    let CfgPointKind::Call { output, target, argument_points, .. } = &projection.kind else { return false; };
    *output > 0 && projection.possible_origins.as_ref().is_none_or(BTreeSet::is_empty)
        && owners.get(&projection.id).is_some_and(|primary|
            borrower_calls.contains(primary) && *primary < projection.id
            && matches!(points.get(primary.0).map(|point| &point.kind), Some(CfgPointKind::Call {
                output: 0, target: original, argument_points: original_arguments, ..
            }) if original == target && original_arguments == argument_points))
}

// Reuse the canonical projected-null endpoint and the sealed access
// cohort. A borrow may leave the owner live; it does not require a move and
// recommit. Only predecessors of this endpoint participate, so neither a
// sibling's explicit release nor its returned view proves anything here.
fn retained_array_failure_receipt(
    result: &FunctionReferenceResult,
    plan: &PrivateRuntimeReadPlan,
) -> Option<ClosedLocalArrayRelease> {
    let cfg = &result.cfg;
    let facts = &result.aggregate;
    let mut endpoints = facts.retained_array_null_endpoints.iter();
    let (&arm, &endpoint) = endpoints.next()?;
    if endpoints.next().is_some() || plan.formal.is_some() { return None; }
    let mut owners = plan.calls.values().filter(|site| !site.inherited && site.phase_root);
    let owner_span = owners.next()?.owner;
    if owners.any(|site| site.owner != owner_span) { return None; }
    let mut allocations = facts.allocation_slots.iter().filter_map(|(&origin, &position)| {
        let point = cfg.points.get(origin.0)?;
        let CfgPointKind::Bind { binding } = &point.kind else { return None };
        (binding.declaration_span == owner_span && point.scope == ReferenceScopeId(0)
            && cfg.allocations.contains(binding)).then_some((origin, position, binding))
    });
    let (origin, allocation, owner) = allocations.next()?;
    if allocations.next().is_some() || origin >= endpoint { return None; }
    let predecessors = retained_failure_cone(&cfg.points, origin, endpoint)?;
    let reaches_endpoint = |point: CfgPointId| predecessors.get(point.0) == Some(&true);
    // The sibling's checked release certifies that the ordinary emitter has a
    // managed backing and live slot for this owner. It is not an endpoint
    // liveness witness and must not be reachable on the selected failure path.
    if !cfg.points.iter().any(|point| !reaches_endpoint(point.id)
        && matches!(&point.kind, CfgPointKind::Release {
            target: ReleaseTarget::Checked { candidates, .. }
        } if matches!(candidates.as_slice(), [candidate]
            if &candidate.place.binding == owner && candidate.place.projections.is_empty())))
    { return None; }

    let mut proved_loans = HashSet::new();
    let mut borrower_calls = HashSet::new();
    for (&ordinal, site) in &plan.calls {
        if site.inherited || site.owner != owner_span || !site.phase_root { continue; }
        let call = cfg.primary_call_point(OccurrenceOrdinal(ordinal))?;
        if !reaches_endpoint(call) { continue; }
        let CfgPointKind::Call { output: 0, argument_points, .. } = &cfg.points.get(call.0)?.kind else { return None };
        let &borrow = argument_points.first()?;
        let CfgPointKind::Borrow { place, loan } = &cfg.points.get(borrow.0)?.kind else { return None };
        if borrow <= origin || !reaches_endpoint(borrow) || &place.binding != owner
            || !place.projections.is_empty() || loan.parent.is_some() || &loan.origin_place.binding != owner
            || loan.mode != ScalarReferenceMutability::Mutable
        { return None; }
        proved_loans.insert(borrow);
        borrower_calls.insert(call);
    }
    if proved_loans.is_empty() || result.proof_points.raw_address_exposures.iter().any(|(point, actual)| {
        reaches_endpoint(*point) && actual.as_ref().is_none_or(|actual| actual == owner)
    }) { return None; }

    let owner_origin = |point: CfgPointId| {
        cfg.points.get(point.0).and_then(|point| point.possible_origins.as_ref()).is_some_and(|origins|
            origins.iter().any(|origin| match cfg.facts.get(origin.0) {
                Some(ReferenceOrigin::Fresh { loan, .. } | ReferenceOrigin::BorrowedFrom { loan, .. }) =>
                    &loan.origin_place.binding == owner,
                _ => false,
            }))
    };
    for point in cfg.points.get(origin.0 + 1..=endpoint.0)?.iter().filter(|point| reaches_endpoint(point.id)) {
        let stays_local = match &point.kind {
            CfgPointKind::Borrow { place, .. } if &place.binding == owner => proved_loans.contains(&point.id),
            CfgPointKind::Read { binding } if binding == owner => false,
            CfgPointKind::Assign { target, .. } if &target.binding == owner =>
                matches!(target.projections.as_slice(), [ReferencePlaceProjection::Index(_)]),
            CfgPointKind::ReadPlace { candidates, pointer_point, .. } =>
                !pointer_point.is_some_and(owner_origin) && candidates.iter().all(|candidate|
                    &candidate.binding != owner || matches!(candidate.projections.as_slice(), [ReferencePlaceProjection::Index(_)])),
            CfgPointKind::Move { owner: actual, place, .. } | CfgPointKind::DeferredMove { owner: actual, place, .. } =>
                actual != owner && &place.binding != owner,
            CfgPointKind::Invalidate { .. } | CfgPointKind::Release { .. }
            | CfgPointKind::AssignThrough { .. } | CfgPointKind::MoveThrough { .. }
            | CfgPointKind::DeferredMoveThrough { .. } | CfgPointKind::ReborrowThrough { .. }
            | CfgPointKind::DeferredArrayElement { .. } => false,
            CfgPointKind::Call { argument_points, .. } =>
                borrower_calls.contains(&point.id) || !argument_points.iter().copied().any(owner_origin)
                    || retained_owner_scalar_projection(&cfg.points, point, &borrower_calls,
                        &result.proof_points.private_runtime_relay_projections),
            CfgPointKind::ReturnOutput { value_point, .. } => !owner_origin(*value_point),
            _ => !owner_origin(point.id),
        };
        if !stays_local { return None; }
    }
    Some(ClosedLocalArrayRelease { receipt: OriginalArrayReceipt { origin, allocation }, arm: arm.0 })
}

impl ClosedAggregates {
    pub(crate) fn private_runtime_pair_members(&self) -> &[BodyKey] {
        &self.private_runtime_pair_members
    }

    pub(crate) fn mark_private_runtime_portable(
        &mut self, local: HashMap<BodyKey, HashSet<usize>>,
    ) -> Result<(), String> {
        let mut pending = Vec::new();
        for (key, calls) in local {
            let plan = self.bodies.get_mut(&key).ok_or("portable caller lost its closed body")?;
            for call in &calls {
                let site = plan.private_runtime_access_calls.get(call).ok_or("portable call lost its exact closed use")?;
                if site.portable_birth.is_none() {
                    return Err("portable call lost its standard construction proof".into());
                }
                pending.push(site.target);
            }
            plan.private_runtime_portable_calls = calls;
        }
        // OR across all incoming arrivals. A once-marked relay never needs
        // another scan or a runtime domain tag.
        while let Some(key) = pending.pop() {
            let plan = self.bodies.get_mut(&key).ok_or("portable call lost its closed sink")?;
            if plan.private_runtime_access_formal.is_none() {
                return Err("portable call lost its exact formal pair".into());
            }
            if !std::mem::replace(&mut plan.private_runtime_portable_formal, true) {
                pending.extend(plan.private_runtime_access_relay_target);
                pending.extend(plan.private_runtime_access_calls.values()
                    .filter(|site| site.inherited).map(|site| site.target));
            }
        }
        Ok(())
    }

    pub(in crate::scalar) fn install_private_runtime_reads(
        &mut self, plans: &PrivateRuntimeReadPlans, reservations: &AggregateReservations,
    ) -> Result<(), String> {
        for (&key, plan) in &plans.projected {
            if plan.result_tree_shape().is_none() && plan.received_trees.is_empty() && plan.formal_trees.is_empty() { continue; }
            if reservations.bodies.get(&key) != Some(&true) {
                return Err("closed indexed tree lost its precise reserved body".into());
            }
            let body = self.bodies.entry(key).or_default();
            let composed = plan.returning.as_ref().is_some_and(|returned| returned.checked_reference)
                || plan.checked_indexed_alternatives.is_some();
            if composed != body.projected_checked_return.is_some()
                || (!plan.forwarded_checked.is_empty() && !body.checked_backing_wrapper.is_some_and(|call|
                    plan.forwarded_checked.contains(&call)))
                || body.projected_tree.replace(plan.clone()).is_some() || body.projected_array_return.is_some()
            { return Err("competing or unsealed indexed tree ownership protocol".into()); }
        }
        for (&key, plan) in &plans.bodies {
            if reservations.bodies.get(&key) != Some(&true)
                && !(plans.generic_writers.contains_key(&key) && reservations.generic_runtime_writers.contains(&key))
            {
                return Err("private runtime array access lost its exact reserved declaration".into());
            }
            let body = self.bodies.entry(key).or_default();
            if plan.formal.is_some() && (body.borrowed_extent_observer.is_some()
                || body.borrowed_extent_forward.is_some() || body.returning.is_some() || !body.inputs.is_empty()
                || body.array_descriptor_identity || body.array_descriptor_return || body.fallible_allocation_leaf
                || body.fallible_allocation_relay || body.checked_backing_producer.is_some()
                || body.checked_backing_wrapper.is_some())
            {
                return Err("private runtime array access has a competing callable protocol".into());
            }
            body.private_runtime_access_formal = plan.formal;
            body.private_runtime_read_forward = plan.forward;
            body.private_runtime_exclusive_relay = plan.exclusive_relay;
            body.private_runtime_reads.clone_from(&plan.accesses);
            body.private_runtime_copy_fields.clone_from(&plan.copy_fields);
            body.private_runtime_copy_writes.clone_from(&plan.copy_writes);
            body.private_runtime_copy_child_store = plan.copy_child_store;
            body.private_runtime_copy_borrows.clone_from(&plan.copy_borrows);
            body.private_runtime_writes.clone_from(&plan.writes);
            body.private_runtime_access_calls.clone_from(&plan.calls);
            body.private_runtime_access_relay_target = plan.relay_target;
            body.private_runtime_access_owners.clone_from(&plan.owners);
            body.private_runtime_phase_owners = plan.calls.values().filter(|site| site.phase_root)
                .map(|site| (site.owner.start, site.owner.end)).collect();
            if let Some(failure) = plan.retained_array_failure {
                if body.local_array_failure.is_some_and(|legacy| legacy != failure) {
                    return Err("retained owner release conflicts with existing exact endpoint".into());
                }
                body.local_array_failure = Some(failure);
            }
            self.private_runtime_pair_members.push(key);
        }
        Ok(())
    }
}

pub(crate) fn private_runtime_read_signature(parameters: &[ScalarType], outputs: &[ScalarOutput]) -> bool {
    matches!(parameters, [ScalarType::CheckedReference {
        mutability: ScalarReferenceMutability::Shared, inner,
    }, ScalarType::U64] if matches!(inner.as_ref(), ScalarType::RuntimeArray { element, .. }
        if ordinary_value(element)))
        && matches!(outputs, [output] if ordinary_value(&output.ty))
}

/// Shape only. Authorization requires the distinct exact field and Copy
/// layout receipts plus a closed, original-owner caller cohort.
pub(crate) fn private_runtime_copy_read_signature(parameters: &[ScalarType], outputs: &[ScalarOutput]) -> bool {
    matches!(parameters, [ScalarType::CheckedReference {
        mutability: ScalarReferenceMutability::Shared, inner,
    }, ScalarType::U64] if matches!(inner.as_ref(), ScalarType::RuntimeArray { element, .. }
        if matches!(element.as_ref(), ScalarType::Struct(_))))
        && matches!(outputs, [output] if ordinary_value(&output.ty))
}

pub(crate) fn private_runtime_copy_return_signature(parameters: &[ScalarType], outputs: &[ScalarOutput]) -> bool {
    matches!(parameters, [ScalarType::CheckedReference {
        mutability: ScalarReferenceMutability::Shared, inner,
    }, ScalarType::U64] if matches!(inner.as_ref(), ScalarType::RuntimeArray { element, .. }
        if matches!(element.as_ref(), ScalarType::Struct(_))))
        && matches!(outputs, [ScalarOutput { ty: ScalarType::CheckedReference {
            mutability: ScalarReferenceMutability::Shared, inner,
        }, .. }] if ordinary_value(inner))
}

pub(in crate::scalar) fn projected_generic_copy_returner(function: &ScalarFunction) -> bool {
    !function.generic_parameters.is_empty() && function.overload_arms.is_empty()
        && matches!(&function.signature, ScalarType::Callable { parameters, outputs }
            if private_runtime_copy_return_signature(parameters, &outputs.outputs))
}

pub(in crate::scalar) fn projected_generic_writer_element(
    function: &ScalarFunction,
) -> Option<&ScalarType> {
    let ScalarType::Callable { parameters, outputs } = &function.signature else { return None; };
    let [ScalarType::CheckedReference { mutability: ScalarReferenceMutability::Mutable, inner },
        ScalarType::U64, value] = parameters.as_slice() else { return None; };
    let ScalarType::RuntimeArray { element, .. } = inner.as_ref() else { return None; };
    if !(outputs.outputs.is_empty() || matches!(outputs.outputs.as_slice(), [out] if out.ty == ScalarType::Unit))
        || !(scalar_type_equal(element, value) || matches!(element.as_ref(), ScalarType::Struct(_)))
    { return None; }
    (ordinary_value(value) || matches!(value, ScalarType::Named { name, .. }
        if function.generic_parameters.iter().any(|param| param.name == *name))).then_some(value)
}

/// Nominate an exact authored store shape. A symbolic element grants no
/// ABI permission: the concrete writer is checked again before lowering.
pub(in crate::scalar) fn projected_generic_writer_candidate(function: &ScalarFunction) -> bool {
    if function.generic_parameters.is_empty() || !function.overload_arms.is_empty()
        || projected_generic_writer_element(function).is_none()
    { return false; }
    let [parameter, index, value] = function.parameters.as_slice() else { return false; };
    let scalar_expression = |root: &ScalarExpression| {
        let mut pending = vec![root];
        while let Some(expr) = pending.pop() {
            match expr {
                ScalarExpression::Name { name, .. } if name == index || name == value => {}
                ScalarExpression::Integer { .. } | ScalarExpression::Boolean { .. } => {}
                ScalarExpression::Unary { operand, .. } => pending.push(operand),
                ScalarExpression::Binary { left, right, .. } => pending.extend([left.as_ref(), right.as_ref()]),
                _ => return false,
            }
        }
        true
    };
    let mut blocks = vec![&function.body];
    let mut has_write = false;
    while let Some(block) = blocks.pop() {
        if block.unsafe_context { return false; }
        for item in &block.items {
            match item {
                ScalarBlockItem::Assignment(assignment) => {
                    let ([target], [rhs]) = (assignment.targets.as_slice(), assignment.values.as_slice()) else { return false; };
                    let destination = match &target.place {
                        ScalarPlace::Field { base, .. } => base.as_ref(),
                        place => place,
                    };
                    let ScalarPlace::Index { base, index: selector, .. } = destination else { return false; };
                    let ScalarPlace::Dereference { pointer, .. } = base.as_ref() else { return false; };
                    if !matches!(pointer.as_ref(), ScalarExpression::Name { name, .. } if name == parameter)
                        || !scalar_expression(selector) || !scalar_expression(rhs)
                    { return false; }
                    has_write = true;
                }
                ScalarBlockItem::Expression(ScalarExpression::UnitIf { condition, then_branch, .. })
                    if scalar_expression(condition) => blocks.push(then_branch),
                ScalarBlockItem::Expression(ScalarExpression::If { condition, then_branch, else_branch, .. })
                    if scalar_expression(condition) => blocks.extend([then_branch, else_branch]),
                _ => return false,
            }
        }
    }
    has_write
}

pub(crate) fn private_runtime_write_signature(parameters: &[ScalarType], outputs: &[ScalarOutput]) -> bool {
    matches!(parameters, [ScalarType::CheckedReference {
        mutability: ScalarReferenceMutability::Mutable, inner,
    }, ScalarType::U64, value] if matches!(inner.as_ref(), ScalarType::RuntimeArray { element, .. }
        if element.as_ref() == value && ordinary_value(value)))
        && (outputs.is_empty() || matches!(outputs, [output] if output.ty == ScalarType::Unit))
}

pub(crate) fn private_runtime_whole_row_signature(parameters: &[ScalarType], outputs: &[ScalarOutput]) -> bool {
    matches!(parameters, [ScalarType::CheckedReference {
        mutability: ScalarReferenceMutability::Mutable, inner,
    }, ScalarType::U64, ScalarType::Struct(value)] if matches!(inner.as_ref(),
        ScalarType::RuntimeArray { element, .. } if matches!(element.as_ref(), ScalarType::Struct(actual) if actual == value)))
        && (outputs.is_empty() || matches!(outputs, [output] if output.ty == ScalarType::Unit))
}

pub(crate) fn private_runtime_copy_write_signature(parameters: &[ScalarType], outputs: &[ScalarOutput]) -> bool {
    matches!(parameters, [ScalarType::CheckedReference {
        mutability: ScalarReferenceMutability::Mutable, inner,
    }, ScalarType::U64, value] if ordinary_value(value) && matches!(inner.as_ref(), ScalarType::RuntimeArray { element, .. }
        if matches!(element.as_ref(), ScalarType::Struct(_))))
        && (outputs.is_empty() || matches!(outputs, [output] if output.ty == ScalarType::Unit))
}

pub(crate) fn private_runtime_copy_child_store_signature(parameters: &[ScalarType], outputs: &[ScalarOutput]) -> bool {
    matches!(parameters, [ScalarType::CheckedReference {
        mutability: ScalarReferenceMutability::Mutable, inner,
    }, ScalarType::U64, value] if ordinary_value(value) && matches!(inner.as_ref(), ScalarType::RuntimeArray { element, .. }
        if matches!(element.as_ref(), ScalarType::Struct(_))))
        && matches!((parameters.get(2), outputs), (Some(value), [out]) if &out.ty == value)
}

fn exclusive_runtime_store_origin(
    cfg: &ScalarReferenceCfg, install: CfgPointId, formal: ByteSpan, field: Option<&ScalarStructFieldId>,
) -> Option<CfgPointId> {
    let store = cfg.points.get(install.0)?;
    let CfgPointKind::AssignThrough { place, pointer_point, rhs_point, candidates, .. } = &store.kind else { return None; };
    let staged = cfg.initial_points.get(install.0)?;
    // The typed assignment stages a scalar, not a reference. A computed
    // scalar RHS may retain no runtime origin set in the completed transfer.
    if !staged.possible_origins.as_ref().is_some_and(BTreeSet::is_empty)
        || !matches!(&staged.kind, CfgPointKind::AssignThrough {
            place: authored, pointer_point: pointer, rhs_point: rhs, ..
        } if authored == place && pointer == pointer_point && rhs == rhs_point)
        || store.possible_origins.as_ref().is_some_and(|origins| !origins.is_empty())
    {
        return None;
    }
    let [candidate] = candidates.as_slice() else { return None; };
    let ReferenceOrigin::BorrowedFrom { parameter: 0, loan } = cfg.facts.get(candidate.origin.0)?
        else { return None; };
    let read = cfg.points.get(pointer_point.0)?;
    let CfgPointKind::Read { binding } = &read.kind else { return None; };
    (rhs_point < pointer_point && pointer_point < &install && read.scope == store.scope
        && binding.declaration_span == formal && loan.mode == ScalarReferenceMutability::Mutable
        && loan.parent.is_none() && loan.origin_place.binding == *binding
        && loan.origin_place.projections.is_empty() && &candidate.loan == loan
        && candidate.place.binding == *binding
        && match (field, candidate.place.projections.as_slice()) {
            (None, [ReferencePlaceProjection::Index(_)]) => true,
            (Some(field), [ReferencePlaceProjection::Index(actual_index), ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(actual_field))]) => {
                let ScalarPlace::Field { base, field: ScalarFieldReference::Resolved(authored_field), .. } = place else { return None; };
                let ScalarPlace::Index { base: owner, index: authored_index, .. } = base.as_ref() else { return None; };
                field == authored_field && field == actual_field
                    && matches!(owner.as_ref(), ScalarPlace::Dereference { .. })
                    && candidate.place.place == *place && candidate.place.binding == loan.origin_place.binding
                    && actual_index == authored_index.as_ref()
            },
            _ => false,
        }
        && read.possible_origins.as_ref().is_some_and(|origins|
            origins.len() == 1 && origins.contains(&candidate.origin)))
        .then_some(*pointer_point)
}

pub(super) fn private_runtime_read_declaration(function: &ScalarFunction) -> bool {
    function.generic_parameters.is_empty() && function.overload_arms.is_empty()
        && crate::scalar::typecheck::is_module_private_name(&function.name)
        && matches!(&function.signature, ScalarType::Callable { parameters, outputs }
            if private_runtime_read_signature(parameters, &outputs.outputs)
                || (!function.body.unsafe_context && private_runtime_copy_read_signature(parameters, &outputs.outputs)))
}

#[derive(Clone, Copy)]
enum PrivateRuntimeAccessRoute {
    Read(ByteSpan),
    Borrow(ByteSpan),
    ChildStore(ByteSpan),
    Write(ByteSpan),
    ExclusiveRelay(ByteSpan),
    Forward { formal: ByteSpan, call: OccurrenceOrdinal, target: Option<BodyKey> },
}

fn closed_private_copy_field_borrow(
    function: &ScalarFunction, result: &FunctionReferenceResult, site: &super::super::control::PrivateCopyFieldBorrow,
    child_store: bool,
) -> Option<ByteSpan> {
    let (holder, write, tail, formal, selector, mode) = match (
        child_store, function.body.items.as_slice(), function.parameter_spans.as_slice(),
    ) {
        (false, [ScalarBlockItem::LocalBinding(holder), ScalarBlockItem::Expression(tail)], [formal, selector]) =>
            (holder, None, tail, formal, selector, ScalarReferenceMutability::Shared),
        (true, [ScalarBlockItem::LocalBinding(holder), ScalarBlockItem::Assignment(write),
            ScalarBlockItem::Expression(tail)], [formal, selector, value]) =>
            (holder, Some((write, value)), tail, formal, selector, ScalarReferenceMutability::Mutable),
        _ => return None,
    };
    let ScalarExpression::Dereference { place: ScalarPlace::Dereference { pointer, .. }, .. } = tail
        else { return None; };
    let [receiver] = holder.receivers.as_slice() else { return None; };
    if holder.fallible_assignment.is_some() || holder.is_allocation
        || function.body.final_output_values.len() != 1
        || !matches!(&holder.value, ScalarExpression::CheckedAddress { mutability, .. } if *mutability == mode)
        || !matches!(pointer.as_ref(), ScalarExpression::Name { .. })
    { return None; }
    let cfg = &result.cfg;
    let points = &cfg.points;
    let parent = points.get(site.parent_read.0)?;
    let CfgPointKind::Read { binding: parent_binding } = &parent.kind else { return None; };
    let [select] = parent.successors.as_slice() else { return None; };
    let select = points.get(select.0)?;
    let CfgPointKind::Read { binding: selector_binding } = &select.kind else { return None; };
    let issuance = points.get(site.issuance.0)?;
    let CfgPointKind::Borrow { place, loan } = &issuance.kind else { return None; };
    let [bind] = issuance.successors.as_slice() else { return None; };
    let bind = points.get(bind.0)?;
    let CfgPointKind::Bind { binding: installed } = &bind.kind else { return None; };
    let [first_use] = bind.successors.as_slice() else { return None; };
    let singleton = |point: &ReferenceFlowPoint, origin| point.possible_origins.as_ref()
        .is_some_and(|origins| origins.len() == 1 && origins.contains(&origin));
    let read = if let Some((assignment, value)) = write {
        let [target] = assignment.targets.as_slice() else { return None; };
        let [rhs_expression @ ScalarExpression::Name { .. }] = assignment.values.as_slice() else { return None; };
        let ScalarPlace::Dereference { pointer: assigned, .. } = &target.place else { return None; };
        if !matches!(assigned.as_ref(), ScalarExpression::Name { .. }) || assignment.receiver.is_some()
            || assignment.receiver_span.is_some() || target.receiver.is_some() || target.receiver_span.is_some()
        { return None; }
        let rhs = points.get(first_use.0)?;
        let CfgPointKind::Read { binding: rhs_binding } = &rhs.kind else { return None; };
        let [write_read] = rhs.successors.as_slice() else { return None; };
        let pointer_read = points.get(write_read.0)?;
        let [install] = pointer_read.successors.as_slice() else { return None; };
        let install = points.get(install.0)?;
        let CfgPointKind::AssignThrough {
            place: destination, pointer_point, rhs_point, candidates, previous_origins, previous_loans,
        } = &install.kind else { return None; };
        let [candidate] = candidates.as_slice() else { return None; };
        if rhs_binding.declaration_span != *value || rhs.source_span.range != expression_span(rhs_expression)
            || !matches!(&pointer_read.kind, CfgPointKind::Read { binding } if binding == installed)
            || pointer_read.source_span.range != expression_span(assigned)
            || !singleton(pointer_read, site.child)
            || destination != &target.place || candidate.place.place != *destination
            || *pointer_point != pointer_read.id || *rhs_point != rhs.id || candidate.origin != site.child
            || &candidate.loan != loan || candidate.place.binding != place.binding
            // AssignThrough resolves the child to its issued projection.
            // ReadPlace below independently retains the dereference suffix.
            || candidate.place.projections != place.projections
            || !previous_origins.is_empty() || !previous_loans.is_empty()
        { return None; }
        let [next] = install.successors.as_slice() else { return None; };
        points.get(next.0)?
    } else {
        points.get(first_use.0)?
    };
    let CfgPointKind::Read { binding: read_binding } = &read.kind else { return None; };
    let [load] = read.successors.as_slice() else { return None; };
    let load = points.get(load.0)?;
    let CfgPointKind::ReadPlace {
        place: loaded_place @ ScalarPlace::Dereference { pointer: loaded_pointer, .. },
        pointer_point: Some(indirect), candidates, reads_origin: false,
    } = &load.kind else { return None; };
    let [loaded] = candidates.as_slice() else { return None; };
    let ReferenceOrigin::BorrowedFrom { parameter: 0, loan: formal_loan } = cfg.facts.get(site.parent.0)? else { return None; };
    let ReferenceOrigin::BorrowedFrom { parameter: 0, loan: child } = cfg.facts.get(site.child.0)? else { return None; };
    let [ReferencePlaceProjection::Dereference(projected_parent), ReferencePlaceProjection::Index(projected_index),
        ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(projected_field))] = place.projections.as_slice() else { return None; };
    let ScalarPlace::Field { base, field: ScalarFieldReference::Resolved(authored_field), .. } = &place.place else { return None; };
    let ScalarPlace::Index { index, .. } = base.as_ref() else { return None; };
    let [(expected_bind, expected_issuance)] = result.proof_points.checked_binding_initializers.as_slice() else { return None; };
    let [return_value] = load.successors.as_slice() else { return None; };
    (parent_binding.declaration_span == *formal && selector_binding.declaration_span == *selector
        && select.successors.as_slice() == [issuance.id] && *expected_issuance == issuance.id
        && *expected_bind == bind.id && select.source_span.range == expression_span(index)
        && installed == read_binding && installed.declaration_span == receiver.name_span
        && loaded_pointer == pointer && loaded.place == *loaded_place
        && *indirect == read.id && points.get(return_value.0).is_some_and(|output|
            matches!(output.kind, CfgPointKind::ReturnOutput { output: 0, value_point, checked: false } if value_point == load.id))
        && formal_loan.origin_place.binding == *parent_binding && formal_loan.parent.is_none()
        && formal_loan.mode == mode && formal_loan.origin_place.projections.is_empty()
        && loan == child && child.origin_place == *place && child.mode == mode
        && child.parent.as_deref() == Some(formal_loan) && projected_parent.as_ref() == formal_loan
        && place.binding == *parent_binding && projected_field == &site.field && authored_field == &site.field
        && projected_index == index.as_ref() && loaded.binding == *parent_binding
        && matches!(loaded.projections.strip_prefix(place.projections.as_slice()),
            Some([ReferencePlaceProjection::Dereference(reaching)]) if reaching.as_ref() == child)
        && singleton(parent, site.parent) && singleton(issuance, site.child)
        && singleton(read, site.child) && singleton(load, site.child))
        .then_some(*formal)
}

/// A published child loan is not the formal itself. Require the exact
/// occurrence of its issuance and the one checked result that retains it.
fn closed_private_copy_field_return(
    function: &ScalarFunction, result: &FunctionReferenceResult,
    site: &super::super::control::PrivateCopyFieldBorrow,
) -> Option<ByteSpan> {
    let [formal, selector] = function.parameter_spans.as_slice() else { return None; };
    let [ScalarBlockItem::LocalBinding(holder),
        ScalarBlockItem::Expression(tail @ ScalarExpression::Name { .. })] = function.body.items.as_slice()
        else { return None; };
    let [receiver] = holder.receivers.as_slice() else { return None; };
    if function.body.unsafe_context || holder.is_allocation || holder.fallible_assignment.is_some()
        || !matches!(&holder.value, ScalarExpression::CheckedAddress {
            mutability: ScalarReferenceMutability::Shared, ..
        }) { return None; }
    let cfg = &result.cfg;
    let point = |id: CfgPointId| cfg.points.get(id.0);
    let next = |id| match point(id)?.successors.as_slice() { [id] => point(*id), _ => None };
    let parent = point(site.parent_read)?;
    let selector_read = next(parent.id)?;
    let issue = next(selector_read.id)?;
    let bind = next(issue.id)?;
    let read = next(bind.id)?;
    let output = next(read.id)?;
    let [contract] = result.checked_contract_returns.as_slice() else { return None; };
    let [(source_bind, source_issue)] = result.proof_points.checked_binding_initializers.as_slice()
        else { return None; };
    let CfgPointKind::Read { binding: parent_binding } = &parent.kind else { return None; };
    let CfgPointKind::Borrow { place, loan } = &issue.kind else { return None; };
    let CfgPointKind::Bind { binding: installed } = &bind.kind else { return None; };
    let ReferenceOrigin::BorrowedFrom { parameter: 0, loan: original } = cfg.facts.get(site.parent.0)?
        else { return None; };
    let ReferenceOrigin::BorrowedFrom { parameter: 0, loan: child } = cfg.facts.get(site.child.0)?
        else { return None; };
    let [ReferencePlaceProjection::Dereference(through), ReferencePlaceProjection::Index(index),
        ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(field))] = place.projections.as_slice()
        else { return None; };
    let singleton = |point: &ReferenceFlowPoint, origin| point.possible_origins.as_ref()
        .is_some_and(|origins| origins.len() == 1 && origins.contains(&origin));
    (parent_binding.declaration_span == *formal
        && matches!(&selector_read.kind, CfgPointKind::Read { binding } if binding.declaration_span == *selector)
        && selector_read.source_span.range == expression_span(index)
        && issue.id == site.issuance && issue.source_span.range == expression_span(&holder.value)
        && *source_issue == issue.id && *source_bind == bind.id
        && installed.declaration_span == receiver.name_span && read.source_span.range == expression_span(tail)
        && matches!(&read.kind, CfgPointKind::Read { binding } if binding == installed)
        && matches!(output.kind, CfgPointKind::ReturnOutput { output: 0, value_point, checked: true } if value_point == read.id)
        && contract.point == output.id && contract.output == 0 && contract.value_point == read.id
        && original.mode == ScalarReferenceMutability::Shared && original.parent.is_none()
        && original.origin_place.binding == *parent_binding && original.origin_place.projections.is_empty()
        && loan == child && child.mode == original.mode && child.origin_place == *place
        && child.parent.as_deref() == Some(original) && through.as_ref() == original
        && place.binding == *parent_binding && field == &site.field
        && singleton(parent, site.parent) && singleton(issue, site.child)
        && singleton(bind, site.child) && singleton(read, site.child) && singleton(output, site.child))
        .then_some(*formal)
}

fn projected_child_result_reads(
    cfg: &ScalarReferenceCfg, issuance: CfgPointId, invocation: CfgPointId,
) -> Option<Vec<CfgPointId>> {
    let point = |id: CfgPointId| cfg.points.get(id.0);
    let next = |id| match point(id)?.successors.as_slice() { [successor] if *successor > id => point(*successor), _ => None };
    let issue = point(issuance)?;
    let call = point(invocation)?;
    let bind = next(call.id)?;
    let CfgPointKind::Borrow { place, loan } = &issue.kind else { return None; };
    let CfgPointKind::Bind { binding: holder } = &bind.kind else { return None; };
    let origins = issue.possible_origins.as_ref()?;
    // Existing contract replay conservatively retains the owner loan.
    // This receipt does not assert non-overlap of unknown child indices.
    if loan.mode != ScalarReferenceMutability::Shared || origins.len() != 1
        || call.possible_origins.as_ref() != Some(origins) || bind.scope != call.scope
    { return None; }
    let mut loads = Vec::new();
    for point in &cfg.points {
        let read = match &point.kind {
            CfgPointKind::Read { binding } if binding == holder => point,
            CfgPointKind::Move { owner, .. } if owner == holder => return None,
            CfgPointKind::Assign { target, .. } if &target.binding == holder => return None,
            _ => continue,
        };
        // Every read of this lexical holder must be the immediate
        // dereference of the exact returned origin. Unrelated branch
        // operations are handled by the owner's CFG, not by this census.
        let load = next(read.id)?;
        let CfgPointKind::ReadPlace { pointer_point: Some(pointer), candidates, reads_origin: false, .. } = &load.kind
            else { return None; };
        let [loaded] = candidates.as_slice() else { return None; };
        if read.id <= bind.id || read.possible_origins.as_ref() != Some(origins)
            || load.possible_origins.as_ref() != Some(origins)
            || loaded.binding != place.binding || *pointer != read.id
            || !matches!(loaded.projections.strip_prefix(place.projections.as_slice()),
                Some([ReferencePlaceProjection::Dereference(reaching)]) if reaching.as_ref() == loan)
            || load.scope != read.scope
        { return None; }
        loads.push(load.id);
    }
    (!loads.is_empty()).then_some(loads)
}

fn private_shared_index_forward(
    cfg: &ScalarReferenceCfg, sites: &FunctionCallSites, function: &ScalarFunction,
) -> Option<(ByteSpan, OccurrenceOrdinal, CfgPointId)> {
    let [view, index] = sites.boundary.parameters.as_slice() else { return None; };
    let [item] = sites.structure.blocks.get(sites.structure.root.0)?.items.as_slice() else { return None; };
    let BlockItemKind::FinalOutput(slot) = &item.kind else { return None; };
    let call = slot.expression;
    let signature = sites.checked_call_signatures.get(&call)?;
    let ScalarType::Callable { outputs, .. } = &function.signature else { return None; };
    let ScalarType::CheckedReference { inner: formal, .. } = &view.ty else { return None; };
    let [ScalarType::CheckedReference { inner: actual, .. }, _] = signature.parameters.as_slice() else { return None; };
    if slot.output != 0 || sites.declared_unsafe_calls.contains(&call.0)
        || !private_runtime_read_signature(&signature.parameters, &signature.outputs.outputs)
        || !same_runtime_array_type(formal, actual)
        || signature.outputs.outputs[0].ty != outputs.outputs[0].ty
    {
        return None;
    }
    // A relay is a return of the very same two formal SSA values, not
    // a general fallthrough body or inference of a second lifetime.
    let points = &cfg.initial_points;
    let (call_site, args) = points.iter().find_map(|point| match &point.kind {
        CfgPointKind::Call { output: 0, target: ResolvedCallTarget::ModuleCallable {
            concrete: ConcreteCallSelection::Declaration, .. }, argument_points, .. } =>
            Some((point, argument_points.as_slice())),
        _ => None,
    })?;
    let [first, second] = args else { return None; };
    if sites.occurrences.get(call.0)?.span != call_site.source_span.range { return None; }
    let [output] = call_site.successors.as_slice() else { return None; };
    for (read, formal, next) in [(*first, view, *second), (*second, index, call_site.id)] {
        let point = points.get(read.0)?;
        let CfgPointKind::Read { binding } = &point.kind else { return None; };
        let OccurrenceNode::Expression(actual) = *sites.structure.edges.get(&(
            OccurrenceParent::Expression(call), OccurrenceEdge::CallArgument(formal.ordinal),
        ))? else { return None; };
        // Runtime-array annotations carry their authored spans. Exact type
        // identity is invariant across the two declarations; provenance is
        // separately authenticated against the argument occurrence and loan.
        let actual_type = sites.structure.checked_types.expressions.get(&actual)?;
        let parameter_type = signature.parameters.get(formal.ordinal)?;
        if binding.declaration_span != formal.span || point.successors.as_slice() != [next]
            || point.scope != call_site.scope || point.source_span.range != sites.occurrences.get(actual.0)?.span
            || scalar_type_identity(actual_type) != scalar_type_identity(parameter_type)
            || !matches!(sites.prepared_plain_name(actual), Some(PlainNameIdentity::Lexical(exact)) if exact == binding)
        {
            return None;
        }
    }
    if !matches!(points.get(output.0)?.kind, CfgPointKind::ReturnOutput { output: 0, value_point, checked: false }
        if value_point == call_site.id)
        || !points.iter().all(|point| match &point.kind {
            CfgPointKind::Entry | CfgPointKind::ScopeEnter | CfgPointKind::ScopeExit | CfgPointKind::Return => true,
            CfgPointKind::Bind { binding } => binding.declaration_span == view.span
                && point.scope == ReferenceScopeId(0)
                && points.first().is_some_and(|entry| entry.successors.as_slice() == [point.id]),
            _ => [*first, *second, call_site.id, *output].contains(&point.id),
        })
    {
        return None;
    }
    Some((view.span, call, call_site.id))
}

fn exclusive_relay_scalar(ty: &ScalarType) -> bool {
    ordinary_value(ty) || matches!(ty, ScalarType::Enum(_))
}

pub(crate) fn exclusive_runtime_relay_signature(parameters: &[ScalarType], outputs: &[ScalarOutput]) -> bool {
    matches!(parameters, [ScalarType::CheckedReference {
        mutability: ScalarReferenceMutability::Mutable, inner,
    }, rest @ ..] if matches!(inner.as_ref(), ScalarType::RuntimeArray { element, .. } if ordinary_value(element))
        && rest.iter().all(exclusive_relay_scalar))
        && (matches!(outputs, [output] if output.ty == ScalarType::Unit)
            || outputs.iter().all(|output| exclusive_relay_scalar(&output.ty)))
}

fn ordinary_scalar_tail_pair(types: &[ScalarType]) -> bool {
    matches!(types, [first, second] if ordinary_value(first) && ordinary_value(second))
}

fn exact_exclusive_runtime_relay(
    cfg: &ScalarReferenceCfg, sites: &FunctionCallSites, function: &ScalarFunction,
    declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
    facts: &CallablePointFacts, conditional_inputs: &BTreeMap<CfgPointId, ConditionalInputRegion>,
) -> Option<(ByteSpan, Vec<(usize, PrivateRuntimePairCall)>)> {
    let ScalarType::Callable { parameters, outputs } = &function.signature else { return None };
    if !exclusive_runtime_relay_signature(parameters, &outputs.outputs)
        || function.body.unsafe_context || !facts.raw_address_exposures.is_empty()
        || !sites.declared_unsafe_calls.is_empty() || !sites.callable_escapes.is_empty()
        || !sites.allocation_length_call_targets.is_empty() || !sites.structure.module_storage_uses.is_empty()
        || !cfg.allocations.is_empty()
    { return None; }
    let formal = sites.boundary.parameters.first()?.span;
    let entry = cfg.points.first()?;
    let original = entry.source_span.range;
    let [entry_bind] = entry.successors.as_slice() else { return None; };
    let bound = cfg.points.get(entry_bind.0)?;
    let CfgPointKind::Bind { binding: formal_binding } = &bound.kind else { return None; };
    if formal_binding.declaration_span != formal || formal_binding.function_span != original
        || bound.scope != ReferenceScopeId(0) || !matches!(entry.kind, CfgPointKind::Entry)
    { return None; }
    let singleton_formal_loan = |point: &ReferenceFlowPoint| -> Option<&ReferenceLoanId> {
        let origins = point.possible_origins.as_ref()?;
        if origins.len() != 1 { return None; }
        let ReferenceOrigin::BorrowedFrom { parameter: 0, loan } = cfg.facts.get(origins.first()?.0)?
            else { return None; };
        (loan.mode == ScalarReferenceMutability::Mutable
            && &loan.origin_place.binding == formal_binding
            && loan.origin_place.projections.is_empty() && loan.parent.is_none()).then_some(loan)
    };
    singleton_formal_loan(bound)?;
    let mut predecessors = HashMap::new();
    for point in &cfg.points {
        for &next in &point.successors {
            predecessors.entry(next).and_modify(|prior: &mut Option<CfgPointId>| *prior = None)
                .or_insert(Some(point.id));
        }
    }
    let mut scalar_locals = HashSet::new();
    let mut binding_outputs = HashMap::new();
    for (block, region) in sites.structure.blocks.iter().enumerate() {
        for item in &region.items {
            let BlockItemKind::Binding(binding) = &item.kind else { continue; };
            scalar_locals.extend(binding.receivers().iter().filter(|receiver| exclusive_relay_scalar(&receiver.ty))
                .map(|receiver| receiver.span));
            if let BindingInitialization::Outputs(outputs) = &binding.initialization {
                if !outputs.secondary.is_empty() && binding_outputs.insert(outputs.primary,
                    (BlockOrdinal(block), item.position, binding, outputs)).is_some()
                { return None; }
            }
        }
    }
    let mut exact = HashSet::from([*entry_bind]);
    // Recognize only the prepared scalar pair at the terminal conditional.
    // Its merged points carry no ownership and do not add a call edge.
    let scalar_tail = (|| {
        let structure = &sites.structure;
        let slots: Vec<_> = structure.blocks.get(structure.root.0)?.final_outputs().collect();
        let primary = slots.first()?;
        let projection = structure.conditional_output_projections.get(&primary.expression)?;
        if !ordinary_scalar_tail_pair(&projection.types) || slots.len() != projection.types.len()
            || slots.len() != outputs.outputs.len() || slots.iter().enumerate().any(|(index, slot)|
                slot.output != index || slot.expression != primary.expression
                    || slot.item != primary.item || slot.span != primary.span
                    || projection.types[index] != outputs.outputs[index].ty)
        { return None; }
        let mut regions = conditional_inputs.values().filter(|region| region.expression == primary.expression);
        let region = regions.next()?;
        if regions.next().is_some() { return None; }
        let ConditionalRegion::Value { then_block, else_block, .. } = sites.conditionals.get(&primary.expression)?
            else { return None; };
        let points = &cfg.points;
        let branch = points.get(region.branch.0)?;
        if !matches!(branch.kind, CfgPointKind::Branch { .. }) || branch.scope != entry.scope
            || branch.successors.as_slice() != region.entries
        { return None; }
        let mut arms = Vec::new();
        for (side, block) in [then_block, else_block].into_iter().enumerate() {
            let terminal = points.get(region.terminals[side].0)?;
            let start = points.get(region.entries[side].0)?;
            if !matches!(start.kind, CfgPointKind::ScopeEnter) || !matches!(terminal.kind, CfgPointKind::ScopeExit)
                || start.scope != terminal.scope || terminal.scope == entry.scope
                || terminal.successors.as_slice() != [region.join]
            { return None; }
            let values: Vec<_> = structure.blocks.get(block.0)?.final_outputs().collect();
            if values.len() != slots.len() { return None; }
            arms.push((start, terminal, values));
        }
        let no_origin = |point: &ReferenceFlowPoint| point.possible_origins.as_ref().is_none_or(BTreeSet::is_empty);
        let mut next = region.join;
        let mut projections = Vec::new();
        for (lane, ty) in projection.types.iter().enumerate() {
            let point = points.get(next.0)?;
            let CfgPointKind::ConditionalOutput { then_point, else_point } = point.kind else { return None; };
            if point.scope != entry.scope || point.source_span.range != primary.span || !no_origin(point) {
                return None;
            }
            for ((start, terminal, values), value) in arms.iter().zip([then_point, else_point]) {
                let output = points.get(value.0)?;
                let slot = values.get(lane)?;
                if slot.output != lane || structure.checked_types.expressions.get(&slot.expression) != Some(ty)
                    || !(start.id < value && value < terminal.id) || output.scope != terminal.scope
                    || output.source_span.range != sites.occurrences.get(slot.expression.0)?.span
                    || !no_origin(output)
                { return None; }
            }
            projections.push(point.id);
            next = linear_successor(points, point.id)?;
        }
        for (lane, value) in projections.iter().copied().enumerate() {
            let point = points.get(next.0)?;
            if point.scope != entry.scope || point.source_span.range != primary.span || !no_origin(point)
                || !matches!(point.kind, CfgPointKind::ReturnOutput { output, value_point, checked: false }
                    if output == lane && value_point == value)
            { return None; }
            next = linear_successor(points, point.id)?;
        }
        Some(projections)
    })();
    exact.extend(scalar_tail.into_iter().flatten());
    let mut calls = Vec::new();
    for occurrence in &sites.call_occurrences {
        let ordinal = occurrence.ordinal;
        let call = cfg.primary_call_point(ordinal)?;
        let call_point = cfg.points.get(call.0)?;
        let no_origin = |point: &ReferenceFlowPoint| point.possible_origins.as_ref().is_none_or(BTreeSet::is_empty);
        // These checked scalar conversions cannot receive or expose the
        // backing. Lowering remains the ordinary Core operation.
        if let CfgPointKind::Call {
            target: ResolvedCallTarget::Core(operation @ (CoreOperationId::IntExtend | CoreOperationId::IntTrunc
                | CoreOperationId::FloatToSintTrunc | CoreOperationId::SintToFloat)),
            expression: ScalarExpression::Call { arguments, .. }, argument_points, output: 0,
        } = &call_point.kind {
            let [argument] = argument_points.as_slice() else { return None; };
            let actual = cfg.points.get(argument.0)?;
            let OccurrenceNode::Expression(input) = *sites.structure.edges.get(&(
                OccurrenceParent::Expression(ordinal), OccurrenceEdge::CallArgument(0),
            ))? else { return None; };
            let types = &sites.structure.checked_types.expressions;
            let input_ty = types.get(&input)?;
            let output_ty = types.get(&ordinal)?;
            let integer = crate::scalar::typecheck::is_integer_type;
            let float = |ty: &ScalarType| matches!(ty, ScalarType::F32 | ScalarType::F64);
            let signed = |ty: &ScalarType| matches!(ty,
                ScalarType::I8 | ScalarType::I16 | ScalarType::I32 | ScalarType::I64 | ScalarType::I128);
            let typed = match operation {
                CoreOperationId::IntExtend | CoreOperationId::IntTrunc => integer(input_ty) && integer(output_ty),
                CoreOperationId::FloatToSintTrunc => float(input_ty) && signed(output_ty),
                CoreOperationId::SintToFloat => signed(input_ty) && float(output_ty),
                _ => false,
            };
            if arguments.len() != 1 || !no_origin(call_point) || !no_origin(actual)
                || actual.scope != call_point.scope || actual.source_span.range != sites.occurrences.get(input.0)?.span
                || !typed
            { return None; }
            exact.insert(call);
            continue;
        }
        let target = target_body(declarations, cfg, call)?;
        let signature = sites.checked_call_signatures.get(&ordinal)?;
        let shared_reader = private_runtime_read_signature(&signature.parameters, &signature.outputs.outputs)
            && matches!((signature.parameters.first(), parameters.first()),
                (Some(ScalarType::CheckedReference { inner: child, .. }),
                    Some(ScalarType::CheckedReference { inner: parent, .. }))
                if same_runtime_array_type(child, parent));
        let owns_argument = shared_reader
            || (exclusive_runtime_relay_signature(&signature.parameters, &signature.outputs.outputs)
                && signature.parameters.first().zip(parameters.first()).is_some_and(|(callee, caller)|
                    scalar_type_identity(callee) == scalar_type_identity(caller)));
        let CfgPointKind::Call {
            target: target_kind @ ResolvedCallTarget::ModuleCallable {
                source: callee, concrete: ConcreteCallSelection::Declaration, ..
            },
            expression: expression @ ScalarExpression::Call { arguments, .. }, argument_points, output: 0,
        } = &call_point.kind else { return None; };
        if arguments.len() != argument_points.len() || argument_points.len() != signature.parameters.len() {
            return None;
        }
        // A checked direct same-module scalar call receives no original
        // owner or derivative reference, and needs no private pair ABI.
        let scalar_companion = !owns_argument && callee == &formal_binding.source
            && signature.parameters.iter().all(exclusive_relay_scalar)
            && signature.outputs.outputs.iter().all(|output|
                output.ty == ScalarType::Unit || exclusive_relay_scalar(&output.ty));
        if !owns_argument && (!scalar_companion || !no_origin(call_point)) { return None; }
        let arity = signature.outputs.outputs.len();
        let grouped_declaration = binding_outputs.get(&ordinal);
        if let Some((_, _, binding, outputs)) = grouped_declaration {
            if binding.receivers().len() != arity || outputs.secondary.len() + 1 != arity
                || !outputs.secondary.iter().enumerate().all(|(lane, output)|
                    matches!(output, BindingOutput::ProjectPrimary { output } if *output == lane + 1))
            { return None; }
        }
        let bound_projection = |lane: usize, producer: &ReferenceFlowPoint| {
            let &(block, item, binding, _) = grouped_declaration?;
            let receiver = binding.receivers().get(lane)?;
            let result = signature.outputs.outputs.get(lane)?;
            let BindingDefinition::Initialized { bind, value } =
                *facts.definitions.get(&(block, item, lane))? else { return None; };
            let install = cfg.points.get(bind.0)?;
            let CfgPointKind::Bind { binding } = &install.kind else { return None; };
            (receiver.position == lane && receiver.ty == result.ty && value == producer.id
                && producer.successors.as_slice() == [bind] && install.scope == producer.scope
                && binding.source == formal_binding.source && binding.function_span == original
                && binding.declaration_span == receiver.span && matches!(binding.kind, ReferenceBindingKind::Declared)
                && install.source_span.range == receiver.span && no_origin(install)).then_some(install)
        };
        let mut producer = call_point;
        for lane in 1..arity {
            let predecessor = if grouped_declaration.is_some() {
                bound_projection(lane - 1, producer)?
            } else { producer };
            let [next] = predecessor.successors.as_slice() else { return None; };
            let projection = cfg.points.get(next.0)?;
            if ((scalar_companion || grouped_declaration.is_some()) && !no_origin(projection))
                || projection.scope != call_point.scope || projection.source_span != call_point.source_span
                || !matches!(&projection.kind, CfgPointKind::Call {
                    target, expression: source, argument_points: inputs, output,
                } if target == target_kind && source == expression && inputs == argument_points && *output == lane)
            { return None; }
            exact.insert(*next);
            producer = projection;
        }
        if grouped_declaration.is_some() {
            if !no_origin(call_point) { return None; }
            bound_projection(arity.checked_sub(1)?, producer)?;
        }
        if scalar_companion {
            for (slot, (&point, ty)) in argument_points.iter().zip(&signature.parameters).enumerate() {
                let actual = cfg.points.get(point.0)?;
                let OccurrenceNode::Expression(argument) = *sites.structure.edges.get(&(
                    OccurrenceParent::Expression(ordinal), OccurrenceEdge::CallArgument(slot),
                ))? else { return None; };
                if actual.scope != call_point.scope || !no_origin(actual)
                    || actual.source_span.range != sites.occurrences.get(argument.0)?.span
                    || sites.structure.checked_types.expressions.get(&argument) != Some(ty)
                { return None; }
            }
            exact.insert(call);
            continue;
        }
        let first = *argument_points.first()?;
        let actual = cfg.points.get(first.0)?;
        let OccurrenceNode::Expression(argument) = *sites.structure.edges.get(&(
            OccurrenceParent::Expression(ordinal), OccurrenceEdge::CallArgument(0),
        ))? else { return None; };
        let checked_type = sites.structure.checked_types.expressions.get(&argument)?;
        // Runtime-array types retain authored spans. Match the checked shape
        // across declarations, then authenticate the exact argument and loan.
        if actual.scope != cfg.points.get(call.0)?.scope
            || actual.source_span.range != sites.occurrences.get(argument.0)?.span
            || scalar_type_identity(checked_type) != scalar_type_identity(&signature.parameters[0])
        { return None; }
        let plain = sites.prepared_plain_name(argument);
        let read = match (&actual.kind, arguments.first()?) {
            (CfgPointKind::Read { binding }, ScalarExpression::Name { .. }) if !shared_reader && binding == formal_binding
                && matches!(plain, Some(PlainNameIdentity::Lexical(lexical)) if lexical == binding) => {
                singleton_formal_loan(actual)?;
                let [moved] = actual.successors.as_slice() else { return None; };
                if !exact_call_argument_move(&cfg.points[first.0], cfg.points.get(moved.0)?, binding, &parameters[0]) {
                    return None;
                }
                exact.insert(*moved);
                first
            }
            (CfgPointKind::Borrow { place, loan }, ScalarExpression::CheckedAddress {
                mutability, place: authored @ ScalarPlace::Dereference {
                    pointer, ..
                }, ..
            }) => {
                let ScalarExpression::Name { span: pointer_span, .. } = pointer.as_ref() else { return None; };
                let mode = if shared_reader { ScalarReferenceMutability::Shared } else { ScalarReferenceMutability::Mutable };
                if plain.is_some() || authored != &place.place
                    || *mutability != mode || loan.mode != mode || &place.binding != formal_binding
                    || loan.origin_place != *place
                { return None; }
                let predecessor = predecessors.get(&first).copied().flatten()?;
                let read = cfg.points.get(predecessor.0)?;
                let CfgPointKind::Read { binding } = &read.kind else { return None; };
                let parent = singleton_formal_loan(read)?;
                if binding != formal_binding || read.successors.as_slice() != [first]
                    || read.scope != actual.scope || read.source_span.range != *pointer_span
                    || loan.parent.as_deref() != Some(parent)
                    || !matches!(place.projections.as_slice(),
                        [ReferencePlaceProjection::Dereference(projected)] if projected.as_ref() == parent)
                    || !actual.possible_origins.as_ref().is_some_and(|origins| origins.len() == 1
                        && origins.iter().all(|id| matches!(cfg.facts.get(id.0),
                            Some(ReferenceOrigin::BorrowedFrom { parameter: 0, loan: child }) if child == loan)))
                    || !matches!(actual.successors.as_slice(), [next] if first < *next && *next <= call)
                { return None; }
                predecessor
            }
            _ => return None,
        };
        exact.extend([call, first, read]);
        calls.push((ordinal.0, PrivateRuntimePairCall { owner: formal, target, inherited: true, projected: false, phase_root: false, portable_birth: None }));
    }
    let mut scalar_groups = HashMap::new();
    let mut scalar_destinations = HashMap::new();
    for group in sites.assignments.values() {
        let mut lanes = Vec::new();
        for slot in group.destinations() {
            let AssignmentReplacement::Resolved(ty) = &slot.replacement else { break; };
            let Some(DirectDestinationIdentity::Existing(binding)) = sites.prepared_direct_destination(slot.destination)
                else { break; };
            if !exclusive_relay_scalar(ty) || binding == formal_binding
                || sites.structure.checked_types.places.get(&slot.destination) != Some(ty)
            { break; }
            lanes.push((slot.target_span, binding));
        }
        if lanes.len() != group.destinations().len() { continue; }
        for &(span, binding) in &lanes {
            if scalar_destinations.insert(span, binding).is_some() { return None; }
        }
        if lanes.len() > 1 && scalar_groups.insert(group.span, lanes).is_some() { return None; }
    }
    let scalar_install = |point: &ReferenceFlowPoint, expected: &ReferenceBindingId| {
        matches!(&point.kind, CfgPointKind::Assign { target, previous_origins, previous_loans, .. }
            if &target.binding == expected && target.projections.is_empty()
                && matches!(target.place, ScalarPlace::Name { .. })
                && previous_origins.is_empty() && previous_loans.is_empty())
            && point.possible_origins.as_ref().is_none_or(BTreeSet::is_empty)
    };
    if calls.is_empty() || !cfg.points.iter().all(|point| exact.contains(&point.id) || match &point.kind {
        CfgPointKind::Entry | CfgPointKind::ScopeEnter | CfgPointKind::ScopeExit | CfgPointKind::Branch { .. }
        | CfgPointKind::Join | CfgPointKind::Return | CfgPointKind::ReturnOutput { checked: false, .. } => true,
        CfgPointKind::Evaluate(value) => neutral_scalar_evaluation(value),
        CfgPointKind::Read { binding } => binding.declaration_span != formal,
        CfgPointKind::Bind { binding } => binding != formal_binding
            && binding.source == formal_binding.source && binding.function_span == original
            && matches!(binding.kind, ReferenceBindingKind::Declared)
            && point.source_span.range == binding.declaration_span
            && scalar_locals.contains(&binding.declaration_span)
            && point.possible_origins.as_ref().is_none_or(BTreeSet::is_empty),
        CfgPointKind::Assign { .. } => scalar_destinations.get(&point.source_span.range)
            .is_some_and(|expected| scalar_install(point, expected)),
        CfgPointKind::CaptureAssignmentPrevious { writes } => scalar_groups.get(&point.source_span.range)
            .is_some_and(|lanes| writes.len() == lanes.len()
                && writes.iter().zip(lanes).all(|(write, (span, binding))|
                    *write > point.id && cfg.points.get(write.0).is_some_and(|install|
                        install.scope == point.scope && install.source_span.range == *span
                            && scalar_install(install, binding)))),
        CfgPointKind::Move { owner, place, ty: ScalarType::Enum(_) }
            if owner != formal_binding && &place.binding == owner && place.projections.is_empty()
                && matches!(place.place, ScalarPlace::Name { .. }) =>
            predecessors.get(&point.id).copied().flatten().and_then(|read| cfg.points.get(read.0))
                .is_some_and(|read| read.scope == point.scope && read.source_span == point.source_span
                    && read.successors.as_slice() == [point.id]
                    && matches!(&read.kind, CfgPointKind::Read { binding } if binding == owner)),
        _ => false,
    }) { return None; }
    Some((formal, calls))
}

impl ProjectReferenceResults {
    pub(in crate::scalar) fn concrete_runtime_writer_plan(&self, function: &ScalarFunction, row_policy: Option<CopyPolicy>) -> Option<ClosedBody> {
        if !self.errors().is_empty() { return None; }
        let result = self.function_result(0, 0, None)?;
        if let [site] = result.proof_points.private_runtime_formal_copy_borrows.as_slice() {
            if !result.proof_points.raw_address_exposures.is_empty() { return None; }
            let formal = closed_private_copy_field_return(function, result, site)?;
            return Some(ClosedBody { private_runtime_access_formal: Some(formal),
                private_runtime_copy_borrows: [(site.leaf.0, (site.prefix.0, site.field.clone()))].into(),
                ..Default::default()
            });
        }
        let stores = &result.proof_points.private_runtime_formal_stores;
        if stores.is_empty() || !result.proof_points.raw_address_exposures.is_empty()
        { return None; }
        let formal = result.cfg.points.iter().find_map(|point| {
            let CfgPointKind::AssignThrough { pointer_point, .. } = point.kind else { return None; };
            if !stores.contains_key(&point.id) { return None; }
            let CfgPointKind::Read { binding } = &result.cfg.points.get(pointer_point.0)?.kind else { return None; };
            Some(binding.declaration_span)
        })?;
        let whole_rows = &result.proof_points.private_runtime_formal_whole_row_stores;
        if !whole_rows.is_empty() {
            let ScalarType::Callable { parameters, .. } = &function.signature else { return None; };
            let [_, _, parameter] = parameters.as_slice() else { return None; };
            let [_, _, formal_value] = function.parameter_spans.as_slice() else { return None; };
            let owning = match row_policy { Some(CopyPolicy::Move) => true, Some(CopyPolicy::Copy) => false, _ => return None };
            for &id in whole_rows {
                let store = result.cfg.points.get(id.0)?;
                let CfgPointKind::AssignThrough { rhs_point, pointer_point, .. } = &store.kind else { return None; };
                let rhs = result.cfg.points.get(rhs_point.0)?;
                let CfgPointKind::Read { binding } = &rhs.kind else { return None; };
                let [next] = rhs.successors.as_slice() else { return None; };
                let next = result.cfg.points.get(next.0)?;
                if binding.declaration_span != *formal_value || rhs.scope != store.scope
                    || owning != exact_call_argument_move(rhs, next, binding, parameter)
                    || next.id > *pointer_point
                { return None; }
            }
        }
        let copy_stores = &result.proof_points.private_runtime_formal_copy_stores;
        let allowed = stores.keys().map(|&site| exclusive_runtime_store_origin(
            &result.cfg, site, formal, copy_stores.get(&site).map(|(_, field)| field),
        )).collect::<Option<HashSet<_>>>()?;
        if result.cfg.points.iter().any(|point| match &point.kind {
            CfgPointKind::Read { binding } if binding.declaration_span == formal => !allowed.contains(&point.id),
            CfgPointKind::AssignThrough { .. } => !stores.contains_key(&point.id),
            CfgPointKind::Call { .. } | CfgPointKind::Release { .. } | CfgPointKind::Invalidate { .. }
            | CfgPointKind::ReborrowThrough { .. } | CfgPointKind::Borrow { .. } => true,
            _ => false,
        }) { return None; }
        Some(ClosedBody { private_runtime_access_formal: Some(formal),
            private_runtime_whole_row_writes: result.proof_points.private_runtime_formal_whole_row_stores.iter()
                .map(|site| stores[site].0).collect(),
            private_runtime_writes: stores.values().map(|occurrence| occurrence.0).collect(),
            private_runtime_copy_writes: copy_stores.iter().map(|(point, (leaf, field))|
                (leaf.0, (stores[point].0, field.clone()))).collect(),
            ..Default::default() })
    }

    fn validate_deferred_indexed_ownership(&self, plans: &PrivateRuntimeReadPlans, errors: &mut Vec<ReferenceAnalysisError>) {
        // No deferred operation is accepted from a typed candidate
        // alone. Only the exact completed caller protocol owns its point.
        for &(module, item) in &self.pending_runtime_reads {
            let Some(declaration) = self.function_result(module, item, None) else { continue; };
            for (arm, body) in std::iter::once((None, declaration)).chain(
                declaration.arms.iter().enumerate().map(|(arm, result)| (Some(arm), result)))
            {
                let closed = plans.projected.get(&(module, item, arm));
                for (point, receipt) in body.proof_points.indexed_input_checked_results() {
                    if !closed.is_some_and(|plan| plan.owns_checked_input_result(point, receipt)) {
                        errors.push(ReferenceAnalysisError::MissingContext {
                            source_span: body.cfg.points[point.0].source_span.clone(),
                            reason: ReferenceAnalysisErrorReason::MissingDereferencedArrayExtent,
                        });
                    }
                }
                if body.proof_points.deferred_indexed_owner_releases.is_empty()
                    && body.proof_points.deferred_indexed_owner_accesses.is_empty() { continue; }
                // A real instantiated body re-derives all local obligations.
                // The template does not claim a layout, origin or release.
                if plans.generic_tree_receivers.contains_key(&(module, item, arm)) { continue; }
                for &(point, whole) in &body.proof_points.deferred_indexed_owner_releases {
                    if !closed.is_some_and(|closed| if whole { closed.indexed_root_release_points.contains(&point) }
                        else { closed.indexed_release_points.contains(&point) }) {
                        errors.push(ReferenceAnalysisError::MissingContext {
                            source_span: body.cfg.points[point.0].source_span.clone(),
                            reason: if whole { ReferenceAnalysisErrorReason::UnprovedIndexedRootRelease }
                                else { ReferenceAnalysisErrorReason::UnprovedIndexedChildRelease },
                        });
                    }
                }
                if !body.proof_points.deferred_indexed_owner_accesses.is_empty() {
                    let access_points: HashSet<_> = closed.into_iter()
                        .flat_map(|closed| closed.indexed_accesses.values().map(|access| access.point)).collect();
                    for &point in &body.proof_points.deferred_indexed_owner_accesses {
                        if access_points.contains(&point) { continue; }
                        let write = body.proof_points.indexed_owner_accesses[&point].write;
                        errors.push(ReferenceAnalysisError::MissingContext {
                            source_span: body.cfg.points[point.0].source_span.clone(),
                            reason: if write { ReferenceAnalysisErrorReason::MissingDereferencedArrayWriteExtent }
                                else { ReferenceAnalysisErrorReason::MissingDereferencedArrayExtent },
                        });
                    }
                }
            }
        }
    }

    fn exact_tree_generic_arguments<'a>(
        &self, site @ (module, item, arm): BodyKey, project: &ScalarProject,
        reservations: &AggregateReservations, uses: &IndexedTreeCallableCensus,
        declarations: &HashMap<(&SourceIdentity, ByteSpan), (usize, usize)>,
        module_at: &impl Fn(usize) -> Option<ModuleInput<'a>>,
    ) -> Option<Vec<Vec<ScalarType>>> {
        let ScalarItem::Function(declaration) = project.modules.get(module)?.items.get(item)? else { return None; };
        if arm.is_some() || declaration.generic_parameters.is_empty() || !declaration.overload_arms.is_empty()
            || uses.declaration_escapes.contains(&(module, item)) || uses.exact_external_uses.contains(&site)
        { return None; }
        let mut selected = uses.instantiated_initializers.get(&site).cloned().unwrap_or_default();
        let calls = uses.consumers.get(&site).into_iter().flatten();
        for call in calls {
            if reservations.bodies.get(&call.body) != Some(&true) { return None; }
            let cfg = self.reference_cfg(call.body.0, call.body.1, call.body.2)?;
            let actual = cfg.primary_call_point(call.occurrence)?;
            let CfgPointKind::Call { output: 0, expression: ScalarExpression::Call { type_arguments, .. },
                target: ResolvedCallTarget::ModuleCallable { concrete: ConcreteCallSelection::Declaration, .. }, .. } =
                &cfg.points.get(actual.0)?.kind else { return None; };
            if target_body(declarations, cfg, actual)? != site { return None; }
            let consumer = module_at(call.body.0)?.calls.function_body(call.body.1, call.body.2)?;
            let signature = consumer.checked_call_signatures.get(&call.occurrence)?;
            let substitutions = declaration.generic_parameters.iter().zip(type_arguments)
                .map(|(formal, actual)| (formal.name.clone(), actual.ty.clone())).collect();
            let ScalarType::Callable { parameters, outputs } = crate::scalar::substitute_type(&declaration.signature, &substitutions)
                else { return None; };
            if !signature.parameters.iter().map(scalar_type_identity).eq(parameters.iter().map(scalar_type_identity))
                || !signature.outputs.outputs.iter().map(|output| scalar_type_identity(&output.ty))
                    .eq(outputs.outputs.iter().map(|output| scalar_type_identity(&output.ty)))
            { return None; }
            selected.push(type_arguments.iter().map(|arg| arg.ty.clone()).collect());
        }
        if selected.is_empty() || selected.iter().any(|args| args.len() != declaration.generic_parameters.len()) {
            return None;
        }
        let mut variants = HashSet::new();
        selected.retain(|args| variants.insert(args.iter().map(scalar_type_identity).collect::<Vec<_>>()));
        Some(selected)
    }

    pub(in crate::scalar) fn checked_projected_generic_cohorts(
        &self, project: &ScalarProject, calls: &ProjectCallSiteResults,
        inline_calls: &crate::scalar::anonymous_callable::InlineCheckedCalls,
        tree_plans: &BTreeMap<BodyKey, crate::scalar::control::ClosedProjectedOwner>,
    ) -> Option<Vec<CheckedProjectedGenericCohort>> {
        let module_at = |module: usize| {
            let row = project.modules.get(module)?;
            let calls = calls.modules.get(module)?.as_ref().ok()?;
            Some(ModuleInput { source: &row.source, items: &row.items, structs: &row.structs, calls })
        };
        let candidates: Vec<_> = project.modules.iter().enumerate().flat_map(|(module, row)|
            row.items.iter().enumerate().filter_map(move |(item, entry)| {
                let ScalarItem::Function(function) = entry else { return None; };
                if !function.overload_arms.is_empty() || function.body.unsafe_context || !crate::scalar::typecheck::is_module_private_name(&function.name)
                { return None; }
                let ScalarType::Callable { outputs, .. } = &function.signature else { return None; };
                let [output] = outputs.outputs.as_slice() else { return None; };
                let ScalarType::CheckedReference { mutability, .. } = &output.ty else { return None; };
                Some(((module, item, None), *mutability, !function.generic_parameters.is_empty()))
            })).collect();
        if !candidates.iter().any(|&(_, _, generic)| generic) { return Some(Vec::new()); }
        let mut declarations = HashMap::new();
        let mut reservations = AggregateReservations::default();
        for (module, row) in project.modules.iter().enumerate() {
            for (item, entry) in row.items.iter().enumerate() {
                let ScalarItem::Function(function) = entry else { continue; };
                declarations.insert((&row.source, function.name_span), (module, item));
                let key = (module, item, None);
                reservations.bodies.insert(key, function.generic_parameters.is_empty() && function.overload_arms.is_empty());
                for (ordinal, arm) in function.overload_arms.iter().enumerate() {
                    reservations.bodies.insert((module, item, Some(ordinal)), arm.generic_parameters.is_empty() && arm.overload_arms.is_empty());
                }
            }
        }
        let uses = IndexedTreeCallableCensus::collect(&reservations, &module_at, &declarations,
            calls.modules.iter().filter_map(|module| Some(&module.as_ref().ok()?.initialization)), None, None)?;
        let mut receiver_indices = BTreeMap::new();
        let mut receiver_aliases = BTreeMap::new();
        struct Relay {
            mode: ScalarReferenceMutability,
            leaves: BTreeSet<usize>,
            reached: BTreeMap<usize, BTreeSet<ConcreteCheckedRecipe>>,
            propagated: BTreeSet<ConcreteCheckedRecipe>,
        }
        struct Receive {
            use_: ProjectedCheckedUse,
            root: usize,
            mode: ScalarReferenceMutability,
            variants: BTreeSet<ConcreteCheckedRecipe>,
        }
        let mut recipes = BTreeMap::new();
        let mut ordinary = BTreeMap::new();
        let mut relays = BTreeMap::<BodyKey, Relay>::new();
        let mut receivers = BTreeMap::<(BodyKey, usize), Receive>::new();
        let mut use_census = BTreeMap::new();
        let mut pending = Vec::new();
        for (key, mode, generic) in candidates {
            let collect = || {
                if uses.instantiated_initializers.contains_key(&key) { return None; }
                let sites = uses.consumers.get(&key)?;
                let (instances, ordinary_owner) = if generic {
                    (self.exact_tree_generic_arguments(key, project, &reservations, &uses, &declarations, &module_at)?, None)
                } else {
                    if uses.declaration_escapes.contains(&(key.0, key.1)) || uses.exact_external_uses.contains(&key)
                        || !sites.iter().any(|site| module_at(site.body.0).and_then(|input|
                            input.calls.function_body(site.body.1, site.body.2)).is_some_and(|caller|
                                caller.call_occurrences.len() > 1 && matches!(caller.boundary.root_outputs.as_slice(),
                                    [RootOutputType { output: 0, ty: ScalarType::CheckedReference { .. } }])))
                    { return None; }
                    let calls = module_at(key.0)?.calls.function_body(key.1, key.2)?;
                    if calls.has_declared_unsafe_calls() || !calls.boundary.parameters.iter().all(|parameter| ordinary_value(&parameter.ty)) {
                        return None;
                    }
                    let [RootOutputType { output: 0, ty: ScalarType::CheckedReference { inner, .. } }] =
                        calls.boundary.root_outputs.as_slice() else { return None; };
                    if !ordinary_value(inner) { return None; }
                    let root = calls.structure.blocks.get(calls.structure.root.0)?;
                    let mut outputs = root.final_outputs();
                    let returned = outputs.next().filter(|slot| slot.output == 0)?;
                    if outputs.next().is_some() { return None; }
                    let query = self.projected_array_extents(key.0, key.1, key.2)?;
                    let exact = if let Some((_, _, _, field)) = query.checked_returned_backing(returned.expression) {
                        crate::scalar::static_calls::projected_fields(project, field)
                            .and_then(|lanes| query.closed_checked_returned_owner(&lanes, returned.expression))
                    } else {
                        query.closed_indexed_checked_alternatives_for_mode(project, returned.expression, inner, mode)
                    }?;
                    (vec![Vec::new()], Some(exact))
                };
                let ids: HashMap<_, _> = instances.iter().enumerate().map(|(variant, arguments)|
                    (arguments.iter().map(scalar_type_identity).collect::<Vec<_>>(), variant)).collect();
                let observed = sites.iter().map(|call| {
                    let cfg = self.reference_cfg(call.body.0, call.body.1, call.body.2)?;
                    let at = cfg.primary_call_point(call.occurrence)?;
                    let CfgPointKind::Call { expression: ScalarExpression::Call { type_arguments, .. }, .. } =
                        &cfg.points.get(at.0)?.kind else { return None; };
                    let variant = *ids.get(&type_arguments.iter().map(|argument| scalar_type_identity(&argument.ty)).collect::<Vec<_>>())?;
                    Some((key, *call, ConcreteCheckedVariants::from([(key, variant)]), mode))
                }).collect::<Option<Vec<_>>>()?;
                Some((instances, observed, ordinary_owner))
            };
            if let Some((instances, observed, ordinary_owner)) = collect() {
                if let Some(plan) = ordinary_owner { ordinary.insert(key, plan); }
                recipes.insert(key, instances);
                pending.extend(observed);
            }
        }
        let mut rejected = BTreeSet::new();
        while let Some((target, call, variants, mode)) = pending.pop() {
            let mut visit = || {
                if !call.closed || reservations.bodies.get(&call.body) != Some(&true) {
                    return None;
                }
                let result = self.function_result(call.body.0, call.body.1, call.body.2)?;
                let input = module_at(call.body.0)?;
                let sites = input.calls.function_body(call.body.1, call.body.2)?;
                let caller = Body { facts: Some(&result.aggregate), cfg: &result.cfg, sites,
                    source: input.source, is_monomorphic: true, supports_input_result: false };
                let primary = caller.cfg.primary_call_point(call.occurrence)?;
                if target_body(&declarations, caller.cfg, primary) != Some(target) { return None; }
                let use_key = (call.body, call.occurrence.0);
                let used = *use_census.entry((use_key, mode == ScalarReferenceMutability::Mutable)).or_insert_with(|| {
                    let index = if sites.call_occurrences.len() > 1 {
                        receiver_indices.entry(call.body).or_insert_with(|| selected_receiver_index(&caller)).as_ref()
                    } else { None };
                    let aliases = receiver_aliases.entry(call.body).or_insert_with(std::cell::OnceCell::new);
                    classify_closed_projected_use(&caller, call.occurrence, primary, index, aliases, mode)
                });
                if let Some(use_) = used {
                    let receive = receivers.entry(use_key).or_insert_with(|| Receive {
                        use_, mode, root: sites.structure.root.0, variants: BTreeSet::new(),
                    });
                    if receive.use_ != use_ || receive.mode != mode { return None; }
                    receive.variants.extend(variants.iter().copied());
                    return Some(());
                }
                let ScalarItem::Function(function) = input.items.get(call.body.1)? else { return None; };
                let identity = (call.body.0, call.body.1);
                let authored = match call.body.2 { Some(arm) => function.overload_arms.get(arm)?, None => function };
                if !crate::scalar::typecheck::is_module_private_name(&function.name) || authored.body.unsafe_context
                    || uses.declaration_escapes.contains(&identity) || uses.exact_external_uses.contains(&call.body)
                    || uses.instantiated_initializers.contains_key(&call.body)
                { return None; }
                let relay = match relays.entry(call.body) {
                    std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                    std::collections::btree_map::Entry::Vacant(entry) => {
                        let mixed = inline_calls.get(&call.body).and_then(|table| {
                            let (mut selected, _, _) = exact_inline_conditional_return_leaves(
                                &caller, call.body, table, project, self, &declarations, mode)?;
                            let had_inline = selected.iter().any(|leaf| table.calls.contains_key(leaf));
                            selected.retain(|leaf| !table.calls.contains_key(leaf));
                            if let Some(tree) = tree_plans.get(&call.body) {
                                if !tree.forwarded_checked.is_subset(&selected) { return None; }
                                selected.retain(|leaf| !tree.forwarded_checked.contains(leaf));
                            }
                            had_inline.then_some(selected)
                        });
                        let leaves = if let Some(mixed) = mixed {
                            mixed
                        } else if call.body != target && closed_checked_projected_forward(&caller, call.occurrence, target, &declarations, mode, Some(project)).is_some() {
                            BTreeSet::from([call.occurrence.0])
                        } else {
                            let exact = self.projected_array_extents(call.body.0, call.body.1, call.body.2)?;
                            exact_conditional_checked_relay_leaves(&caller, mode, |output, allowed|
                                exact.checked_forward_leaves_for_mode(output, allowed, mode).map(|(leaves, _)| leaves))?
                        };
                        entry.insert(Relay { mode, leaves, reached: BTreeMap::new(), propagated: BTreeSet::new() })
                    }
                };
                if relay.mode != mode || !relay.leaves.contains(&call.occurrence.0) { return None; }
                relay.reached.entry(call.occurrence.0).or_default().extend(variants.iter().copied());
                // Propagate only new grounded alternatives. This is the
                // provisional reachability frontier, not emission authority;
                // a complete component is required after the graph saturates.
                let added: Vec<_> = variants.iter().copied().filter(|&variant| relay.propagated.insert(variant)).collect();
                if !added.is_empty() {
                    let added = ConcreteCheckedVariants::from(added);
                    pending.extend(uses.consumers.get(&call.body)?.iter().map(|next| (call.body, *next, added.clone(), mode)));
                }
                Some(())
            };
            if visit().is_none() { rejected.extend(variants.iter().map(|&(recipe, _)| recipe)); }
        }

        // Commit all recipe codecs sharing any physical relay together. A
        // rejected sibling/specialization cannot leave the other branch with
        // an ABI that only writes the hidden original on some executions.
        let mut adjacent = BTreeMap::<BodyKey, Vec<BodyKey>>::new();
        let mut completed = Vec::new();
        for (body, relay) in relays {
            let roots: BTreeSet<_> = relay.reached.values().flat_map(|values| values.iter().map(|&(recipe, _)| recipe)).collect();
            let Some(&first) = roots.first() else { continue; };
            if relay.reached.len() != relay.leaves.len() {
                rejected.extend(roots);
                continue;
            }
            for &other in roots.iter().skip(1) {
                adjacent.entry(first).or_default().push(other);
                adjacent.entry(other).or_default().push(first);
            }
            completed.push((first, body, relay.leaves));
        }

        let mut membership = BTreeMap::<BodyKey, usize>::new();
        let mut cohorts = Vec::new();
        for (&root, _) in &recipes {
            if membership.contains_key(&root) { continue; }
            let component = cohorts.len();
            let mut work = vec![root];
            membership.insert(root, component);
            let mut eligible = true;
            while let Some(next) = work.pop() {
                eligible &= !rejected.contains(&next);
                for &other in adjacent.get(&next).into_iter().flatten() {
                    if let std::collections::btree_map::Entry::Vacant(entry) = membership.entry(other) {
                        entry.insert(component);
                        work.push(other);
                    }
                }
            }
            cohorts.push(eligible.then(|| CheckedProjectedGenericCohort {
                recipes: BTreeMap::new(), ordinary_producers: BTreeMap::new(), receivers: Vec::new(), relays: BTreeMap::new(),
            }));
        }
        for (recipe, variants) in recipes {
            if let Some(cohort) = cohorts[membership[&recipe]].as_mut() {
                if let Some(plan) = ordinary.remove(&recipe) { cohort.ordinary_producers.insert(recipe, plan); }
                else { cohort.recipes.insert(recipe, variants); }
            }
        }
        for (recipe, relay, leaves) in completed {
            if let Some(cohort) = cohorts[membership[&recipe]].as_mut() { cohort.relays.insert(relay, leaves); }
        }
        for ((body, ordinal), receive) in receivers {
            let &(recipe, _) = receive.variants.first()?;
            if let Some(cohort) = cohorts[membership[&recipe]].as_mut() {
                let variants = receive.variants.into_iter().collect::<Vec<_>>().into();
                cohort.receivers.push((body, ordinal, receive.use_, receive.root, variants, receive.mode));
            }
        }
        Some(cohorts.into_iter().flatten().filter(|cohort| !cohort.recipes.is_empty() && !cohort.receivers.is_empty()).collect())
    }

    fn is_indexed_tree_producer_edge(
        &self, project: &ScalarProject, input: &ModuleInput<'_>, body: BodyKey,
        caller: &super::FunctionReferenceResult, call: CfgPointId, occurrence: OccurrenceOrdinal,
    ) -> bool {
        if caller.proof_points.indexed_tree_call_receivers.values().any(|(point, ordinal, _)|
            *point == call && *ordinal == occurrence)
        { return true; }
        let (module, item, arm) = body;
        let Some(ScalarItem::Function(declaration)) = project.modules.get(module).and_then(|row| row.items.get(item))
            else { return false; };
        if !crate::scalar::typecheck::is_module_private_name(&declaration.name) { return false; }
        let function = if let Some(arm) = arm {
            let Some(function) = declaration.overload_arms.get(arm) else { return false; };
            function
        } else { declaration };
        let ScalarType::Callable { parameters, outputs } = &function.signature else { return false; };
        if function.body.unsafe_context || !parameters.iter().all(ordinary_value)
            || !matches!(outputs.outputs.as_slice(), [output] if matches!(&output.ty,
                ScalarType::RuntimeArray { element, .. } if matches!(element.as_ref(), ScalarType::Struct(_))))
        { return false; }
        let Some(sites) = input.calls.function_body(item, arm) else { return false; };
        let Some(block) = sites.structure.blocks.get(sites.structure.root.0) else { return false; };
        if !sites.declared_unsafe_calls.is_empty()
            || !block.items.iter().all(|item| matches!(item.kind, BlockItemKind::Binding(_) | BlockItemKind::FinalOutput(_)))
        { return false; }
        let mut outputs = block.final_outputs();
        let Some(output) = outputs.next().filter(|output| output.output == 0) else { return false; };
        outputs.next().is_none()
            && self.projected_array_extents(module, item, arm)
                .and_then(|query| query.indexed_tree_forward_points(output.expression))
                .is_some_and(|calls| calls.contains(&call))
    }

    pub(in crate::scalar) fn indexed_tree_producer_requests(
        &self, project: &ScalarProject, calls: &ProjectCallSiteResults,
    ) -> Option<BTreeMap<BodyKey, Vec<Vec<ScalarType>>>> {
        let module_at = |module: usize| {
            let row = project.modules.get(module)?;
            let sites = calls.modules.get(module)?.as_ref().ok()?;
            Some(ModuleInput { source: &row.source, items: &row.items, structs: &row.structs, calls: sites })
        };
        let mut declarations = HashMap::new();
        let mut reservations = AggregateReservations::default();
        let mut candidates = Vec::new();
        for (module, row) in project.modules.iter().enumerate() {
            for (item, entry) in row.items.iter().enumerate() {
                let ScalarItem::Function(function) = entry else { continue; };
                declarations.insert((&row.source, function.name_span), (module, item));
                let key = (module, item, None);
                reservations.bodies.insert(key, function.generic_parameters.is_empty() && function.overload_arms.is_empty());
                for (arm, alternative) in function.overload_arms.iter().enumerate() {
                    reservations.bodies.insert((module, item, Some(arm)), alternative.generic_parameters.is_empty()
                        && alternative.overload_arms.is_empty());
                }
                if function.generic_parameters.is_empty() || !function.overload_arms.is_empty()
                    || function.body.unsafe_context || !crate::scalar::typecheck::is_module_private_name(&function.name)
                { continue; }
                if matches!(&function.signature, ScalarType::Callable { outputs, .. }
                    if matches!(outputs.outputs.as_slice(), [output] if matches!(&output.ty,
                        ScalarType::RuntimeArray { element, .. }
                            if matches!(element.as_ref(), ScalarType::Struct(_) | ScalarType::Named { .. }))))
                {
                    candidates.push((key, function));
                }
            }
        }
        if candidates.is_empty() { return Some(BTreeMap::new()); }
        let uses = IndexedTreeCallableCensus::collect(&reservations, &module_at, &declarations,
            calls.modules.iter().filter_map(|module| Some(&module.as_ref().ok()?.initialization)), None, None)?;
        let mut instantiated_callers = BTreeMap::new();
        Some(candidates.into_iter().filter_map(|(key @ (module, item, _), declaration)| {
            if uses.declaration_escapes.contains(&(module, item)) || uses.exact_external_uses.contains(&key)
                || uses.instantiated_initializers.contains_key(&key)
            { return None; }
            let consumers = uses.consumers.get(&key)?;
            let mut variants = HashSet::new();
            let mut instances = Vec::new();
            for consumer in consumers {

                let caller = self.function_result(consumer.body.0, consumer.body.1, consumer.body.2)?;
                let occurrence = consumer.occurrence;
                let point = caller.cfg.primary_call_point(occurrence)?;
                let input = module_at(consumer.body.0)?;
                if target_body(&declarations, &caller.cfg, point)? != key
                    || !self.is_indexed_tree_producer_edge(project, &input, consumer.body, caller, point, occurrence)
                { return None; }
                let CfgPointKind::Call { expression: ScalarExpression::Call { type_arguments, .. }, output: 0, .. } =
                    &caller.cfg.points.get(point.0)?.kind else { return None; };
                if declaration.generic_parameters.len() != type_arguments.len() { return None; }
                let substitutions = declaration.generic_parameters.iter().zip(type_arguments)
                    .map(|(parameter, argument)| (parameter.name.clone(), argument.ty.clone())).collect();
                let ScalarType::Callable { parameters, outputs } = crate::scalar::substitute_type(&declaration.signature, &substitutions)
                    else { return None; };
                let sites = module_at(consumer.body.0)?.calls.function_body(consumer.body.1, consumer.body.2)?;
                let signature = sites.checked_call_signatures.get(&occurrence)?;
                if !signature.parameters.iter().map(scalar_type_identity).eq(parameters.iter().map(scalar_type_identity))
                    || !signature.outputs.outputs.iter().map(|row| scalar_type_identity(&row.ty))
                        .eq(outputs.outputs.iter().map(|row| scalar_type_identity(&row.ty)))
                { return None; }
                if reservations.bodies.get(&consumer.body) == Some(&true) {
                    let actual: Vec<_> = type_arguments.iter().map(|argument| argument.ty.clone()).collect();
                    if variants.insert(actual.iter().map(scalar_type_identity).collect::<Vec<_>>()) {
                        instances.push(actual);
                    }
                } else {
                    // Only use this edge for the true closed ordinary-body instantiations
                    // of the receiver. The original template supplies locations, never custody.
                    let caller_instances = instantiated_callers.entry(consumer.body).or_insert_with(||
                        self.exact_tree_generic_arguments(consumer.body, project, &reservations, &uses,
                            &declarations, &module_at)).as_ref()?;
                    let ScalarItem::Function(caller_decl) =
                        project.modules.get(consumer.body.0)?.items.get(consumer.body.1)? else { return None; };
                    for types in caller_instances {
                        let substitutions = caller_decl.generic_parameters.iter().zip(types)
                            .map(|(formal, actual)| (formal.name.clone(), actual.clone())).collect();
                        let actual: Vec<_> = type_arguments.iter().map(|argument|
                            crate::scalar::substitute_type(&argument.ty, &substitutions)).collect();
                        if variants.insert(actual.iter().map(scalar_type_identity).collect::<Vec<_>>()) {
                            instances.push(actual);
                        }
                    }
                }
            }
            (!instances.is_empty()).then_some((key, instances))
        }).collect())
    }

    fn seal_indexed_tree_result_cohorts(
        &self, project: &ScalarProject, calls: &ProjectCallSiteResults,
        plans: &mut PrivateRuntimeReadPlans, concrete_tree_producers: &ConcreteTreeProductions,
        inline_calls: &crate::scalar::anonymous_callable::InlineTreeCalls,
        checked_inline_calls: &crate::scalar::anonymous_callable::InlineCheckedCalls,
    ) -> Option<()> {
        if inline_calls.is_empty() && !self.pending_runtime_reads.iter().any(|&(module, item)| self.function_result(module, item, None)
            .is_some_and(|body| !body.proof_points.indexed_tree_call_receivers.is_empty()
                || body.arms.iter().any(|arm| !arm.proof_points.indexed_tree_call_receivers.is_empty())))
        { return Some(()); }
        let module_at = |module: usize| {
            let row = project.modules.get(module)?;
            let sites = calls.modules.get(module)?.as_ref().ok()?;
            Some(ModuleInput { source: &row.source, items: &row.items, structs: &row.structs, calls: sites })
        };
        let mut declarations = HashMap::new();
        let mut reservations = AggregateReservations::default();
        #[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
        enum Producer {
            Function(BodyKey, Option<usize>),
            Inline(BodyKey, usize),
        }
        use Producer::Function as Named;
        let inline_shape = |key| match key {
            Producer::Inline(body, occurrence) => inline_calls.get(&body)?.calls.get(&occurrence),
            _ => None,
        };
        let mut producers = BTreeMap::new();
        let mut variants = BTreeMap::new();
        for (&key, bodies) in concrete_tree_producers {
            let mut names = HashMap::new();
            for (index, (args, plan)) in bodies.iter().enumerate() {
                if names.insert(args.iter().map(scalar_type_identity).collect::<Vec<_>>(), index).is_some() {
                    return None;
                }
                producers.insert(Named(key, Some(index)), plan.clone());
            }
            variants.insert(key, names);
        }
        let mut forward_candidates = Vec::new();
        for (module, row) in project.modules.iter().enumerate() {
            let input = module_at(module)?;
            for (item, entry) in row.items.iter().enumerate() {
                let ScalarItem::Function(function) = entry else { continue; };
                declarations.insert((&row.source, function.name_span), (module, item));
                let private = crate::scalar::typecheck::is_module_private_name(&function.name);
                for (arm, function) in std::iter::once((None, function)).chain(
                    function.overload_arms.iter().enumerate().map(|(arm, function)| (Some(arm), function)))
                {
                    let key = (module, item, arm);
                    let mono = function.generic_parameters.is_empty() && function.overload_arms.is_empty();
                    reservations.bodies.insert(key, mono);
                    if !mono || function.body.unsafe_context || !private { continue; }
                    let ScalarType::Callable { parameters, outputs } = &function.signature else { continue; };
                    let [output] = outputs.outputs.as_slice() else { continue; };
                    let ScalarType::RuntimeArray { element, .. } = &output.ty else { continue; };
                    if !matches!(element.as_ref(), ScalarType::Struct(_)) || !parameters.iter().all(ordinary_value) { continue; }
                    let Some(sites) = input.calls.function_body(item, arm) else { continue; };
                    if !sites.declared_unsafe_calls.is_empty() { continue; }
                    let Some(block) = sites.structure.blocks.get(sites.structure.root.0) else { continue; };
                    let mut outputs = block.final_outputs();
                    let Some(output) = outputs.next().filter(|output| output.output == 0) else { continue; };
                    if outputs.next().is_some() { continue; }
                    let Some(query) = self.projected_array_extents(module, item, arm) else { continue; };
                    if let Some(plan) = query.closed_indexed_tree_return(&BTreeMap::new(), output.expression, element) {
                        producers.insert(Named(key, None), plan);
                    } else if block.items.iter().all(|item| matches!(item.kind, BlockItemKind::Binding(_) | BlockItemKind::FinalOutput(_))) {
                        if let Some(points) = query.indexed_tree_forward_points(output.expression) {
                            let Some(cfg) = self.reference_cfg(module, item, arm) else { continue; };
                            let calls: BTreeMap<_, _> = sites.call_occurrences.iter().filter_map(|row|
                                cfg.primary_call_point(row.ordinal).map(|point| (point, row.ordinal))).collect();
                            if let Some(edges) = points.into_iter().map(|point|
                                Some((point, *calls.get(&point)?))).collect::<Option<BTreeMap<_, _>>>()
                            {
                                forward_candidates.push((key, output.expression, element.as_ref(), edges));
                            }
                        }
                    }
                }
            }
        }
        if producers.is_empty() && inline_calls.is_empty() { return Some(()); }
        let exact_producer = |cfg, point| -> Option<Producer> {
            let key = target_body(&declarations, cfg, point)?;
            let CfgPointKind::Call { expression: ScalarExpression::Call { type_arguments, .. }, .. }
                = &cfg.points.get(point.0)?.kind else { return None; };
            if type_arguments.is_empty() { return Some(Named(key, None)); }
            let args = type_arguments.iter().map(|arg| scalar_type_identity(&arg.ty)).collect::<Vec<_>>();
            Some(Named(key, Some(*variants.get(&key)?.get(&args)?)))
        };
        let mut forward_users = BTreeMap::<Producer, Vec<Producer>>::new();
        let mut forward_source = BTreeMap::new();
        let mut unresolved = BTreeMap::new();
        for (key, occurrence, element, edges) in forward_candidates {
            let Some(cfg) = self.reference_cfg(key.0, key.1, key.2) else { continue; };
            let Some(sources) = edges.into_iter().map(|(point, call)|
                Some((call.0, exact_producer(cfg, point)?))).collect::<Option<BTreeMap<_, _>>>()
            else { continue; };
            let distinct: BTreeSet<_> = sources.values().copied().collect();
            for &target in &distinct { forward_users.entry(target).or_default().push(Named(key, None)); }
            unresolved.insert(Named(key, None), (distinct.len(), occurrence, element, sources));
        }
        let mut work: Vec<_> = producers.keys().copied().collect();
        while let Some(source) = work.pop() {
            for &wrapper in forward_users.get(&source).into_iter().flatten() {
                if producers.contains_key(&wrapper) { continue; }
                let (remaining, occurrence, element, sources) = unresolved.get_mut(&wrapper)?;
                *remaining = remaining.checked_sub(1)?;
                if *remaining != 0 { continue; }
                let Named((module, item, arm), None) = wrapper else { return None; };
                let Some(query) = self.projected_array_extents(module, item, arm) else { continue; };
                let Some(shapes) = sources.iter().map(|(&call, key)|
                    Some((call, producers.get(key)?.result_tree_shape()?))).collect::<Option<BTreeMap<_, _>>>()
                else { continue; };
                let Some(plan) = query.indexed_tree_forward(*occurrence, element, &shapes) else { continue; };
                forward_source.insert(wrapper, sources.clone());
                producers.insert(wrapper, plan);
                work.push(wrapper);
            }
        }
        let mut module_aliases = calls.module_array_aliases(project);
        let mut unavailable = HashSet::new();
        for module in &calls.modules {
            let module = module.as_ref().ok()?;
            let ModuleInitializationDetail::Occurrences(initializer) = &module.initialization.detail else { return None; };
            unavailable.extend(initializer.structure.exposed_module_callables.iter().cloned());
            unavailable.extend(initializer.callable_escapes.iter().cloned());
            unavailable.extend(initializer.structure.module_callable_writes.iter().filter_map(|(alias, writes)| {
                (&alias.source != &module.initialization.source
                    || module_aliases.get(alias).is_none_or(|family| writes.iter().any(|write| !family.writes.contains(write))))
                    .then_some(alias.clone())
            }));
            unavailable.extend(initializer.call_targets.values().filter_map(|target| match target {
                ModuleInitializationCallTarget::CallableBinding(alias) => Some(alias.clone()),
                _ => None,
            }));
            let mut bodies: Vec<_> = module.functions.values().collect();
            while let Some(body) = bodies.pop() {
                bodies.extend(&body.arms);
                unavailable.extend(body.structure.exposed_module_callables.iter().cloned());
                unavailable.extend(body.callable_escape_occurrences.values().cloned());
                unavailable.extend(body.allocation_length_call_targets.values().filter_map(|target| match target {
                    ResolvedCallTarget::ModuleCallable { source, declaration_span, .. } =>
                        Some(SourceSpan::new(source.clone(), *declaration_span)),
                    _ => None,
                }));
            }
        }
        let mut body_alias_writes = TreeAliasBodyWrites::new();
        for (&body @ (module, item, arm), &authored) in &reservations.bodies {
            let input = module_at(module)?;
            let sites = input.calls.function_body(item, arm)?;
            let mut exact_places = HashSet::new();
            if authored {
                for group in sites.assignments.values() {
                    if group.destinations().len() != 1 || group.rhs_evaluations().len() != 1
                        || group.projected_outputs().len() != 0
                    { continue; }
                    let slot = group.destinations().next()?;
                    let rhs = group.rhs_evaluations().next()?.expression;
                    let Some(DirectDestinationIdentity::Module(alias)) =
                        sites.prepared_direct_destination(slot.destination) else { continue; };
                    let Some(PlainNameIdentity::ModuleValue(target)) = sites.prepared_plain_name(rhs)
                        else { continue; };
                    if &alias.source != input.source || alias.source != target.source
                        || !declarations.contains_key(&(&target.source, target.range))
                        || sites.callable_escape_occurrences.get(&rhs) != Some(target)
                        || !sites.structure.module_callable_writes.get(alias)
                            .is_some_and(|writes| writes.contains(&slot.destination))
                    { continue; }
                    let Some(alias_type) = input.items.iter().find_map(|item| match item {
                        ScalarItem::Binding(binding) if binding.name_span == alias.range =>
                            Some(&binding.declared_type),
                        _ => None,
                    }) else { continue; };
                    let Some(ScalarItem::Function(target_function)) = declarations
                        .get(&(&target.source, target.range))
                        .and_then(|&(_, item)| input.items.get(item))
                    else { continue; };
                    if scalar_type_identity(alias_type) != scalar_type_identity(&target_function.signature) {
                        continue;
                    }
                    let Some(family) = module_aliases.get_mut(alias) else { continue; };
                    family.sources.push((target.clone(), sites.occurrences.get(rhs.0)?.span));
                    exact_places.insert(slot.destination);
                    body_alias_writes.entry(body).or_default().insert(rhs, TreeAliasWrite {
                        alias: alias.clone(), target: target.clone(),
                    });
                }
            }
            unavailable.extend(sites.structure.module_callable_writes.iter().filter_map(|(alias, writes)|
                writes.iter().any(|write| !exact_places.contains(write)).then_some(alias.clone())));
        }
        let alias_producer = |target: &SourceSpan| {
            let &(module, item) = declarations.get(&(&target.source, target.range))?;
            let producer = Named((module, item, None), None);
            producers.get(&producer)?.result_tree_shape()?;
            Some(producer)
        };
        module_aliases.retain(|alias, family| {
            !unavailable.contains(alias) && family.sources.iter().all(|(target, _)| alias_producer(target).is_some())
        });

        let mut alias_installers = BTreeMap::new();
        let mut pending_installers = BTreeMap::new();
        let mut installer_callers = BTreeMap::<BodyKey, Vec<BodyKey>>::new();
        let mut ready_installers = Vec::new();
        let no_writes = HashMap::new();
        for (&body @ (module, item, arm), &authored) in &reservations.bodies {
            if !authored || arm.is_some() { continue; }
            let writes = body_alias_writes.get(&body).unwrap_or(&no_writes);
            let input = module_at(module)?;
            let sites = input.calls.function_body(item, arm)?;
            let ScalarItem::Function(function) = input.items.get(item)? else { return None; };
            if function.body.unsafe_context || !sites.boundary.parameters.iter().all(|parameter| ordinary_value(&parameter.ty))
                || !matches!(sites.boundary.results.as_slice(), [result] if result.ty == ScalarType::Unit)
                || !sites.declared_unsafe_calls.is_empty() || !sites.allocation_length_call_targets.is_empty()
                || !sites.structure.module_storage_uses.is_empty() || !sites.structure.module_array_uses.is_empty()
                || !sites.structure.exposed_module_callables.is_empty() || sites.assignments.len() != writes.len()
                || !sites.callable_escape_occurrences.keys().all(|point| writes.contains_key(point))
            { continue; }
            if !writes.values().all(|write| module_aliases.get(&write.alias).is_some_and(|family|
                family.sources.iter().any(|(target, _)| target == &write.target)))
            { continue; }
            let cfg = self.reference_cfg(module, item, arm)?;
            let mut dependencies = BTreeSet::new();
            let mut exact_calls = BTreeSet::new();
            for call in &sites.call_occurrences {
                let Some(point) = cfg.primary_call_point(call.ordinal) else { break; };
                let Some(target) = target_body(&declarations, cfg, point) else { break; };
                let Some(signature) = sites.checked_call_signatures.get(&call.ordinal) else { break; };
                if !signature.parameters.iter().all(ordinary_value)
                    || !matches!(signature.outputs.outputs.as_slice(), [output] if output.ty == ScalarType::Unit)
                { break; }
                dependencies.insert(target);
                exact_calls.insert(point);
            }
            if exact_calls.len() != sites.call_occurrences.len() { continue; }
            if !cfg.allocations.is_empty() || cfg.points.iter().any(|point|
                !exact_calls.contains(&point.id) && !matches!(&point.kind,
                CfgPointKind::Entry | CfgPointKind::ScopeEnter | CfgPointKind::ScopeExit
                | CfgPointKind::Return | CfgPointKind::ReturnOutput { checked: false, .. }
                | CfgPointKind::Branch { .. } | CfgPointKind::Join | CfgPointKind::Bind { .. }
                | CfgPointKind::Read { .. }
                | CfgPointKind::Evaluate(ScalarExpression::Name { .. } | ScalarExpression::Integer { .. }
                    | ScalarExpression::Float { .. } | ScalarExpression::Char { .. }
                    | ScalarExpression::Boolean { .. } | ScalarExpression::Binary { .. }
                    | ScalarExpression::Unary { .. } | ScalarExpression::If { .. }
                    | ScalarExpression::UnitIf { .. } | ScalarExpression::Block { .. })))
            { continue; }
            let aliases: HashSet<_> = writes.values().map(|write| &write.alias).collect();
            if dependencies.is_empty() { ready_installers.push(body); }
            for dependency in &dependencies {
                installer_callers.entry(*dependency).or_default().push(body);
            }
            pending_installers.insert(body, (dependencies.len(), aliases));
        }
        // Calls with an unknown effect or a cycle cannot ground a proof.
        while let Some(body) = ready_installers.pop() {
            let (_, effects) = pending_installers.remove(&body)?;
            for caller in installer_callers.remove(&body).into_iter().flatten() {
                let (remaining, aliases) = pending_installers.get_mut(&caller)?;
                aliases.extend(effects.iter().copied());
                *remaining = remaining.checked_sub(1)?;
                if *remaining == 0 { ready_installers.push(caller); }
            }
            alias_installers.insert(body, effects);
        }

        // A named function has one result ABI even if several mutable slots
        // name it. Join the entire connected family before closing any caller.
        let mut alias_edges = BTreeMap::<Producer, BTreeSet<Producer>>::new();
        for family in module_aliases.values() {
            let initial = alias_producer(&family.initial)?;
            for (target, _) in &family.sources {
                let target = alias_producer(target)?;
                alias_edges.entry(initial).or_default().insert(target);
                alias_edges.entry(target).or_default().insert(initial);
            }
        }
        let mut alias_shapes = BTreeMap::new();
        let mut alias_projections = BTreeMap::new();
        let mut incompatible_aliases = BTreeSet::new();
        let mut visited_aliases = BTreeSet::new();
        for &start in alias_edges.keys() {
            if !visited_aliases.insert(start) { continue; }
            let mut pending = vec![start];
            let mut members = BTreeSet::from([start]);
            while let Some(member) = pending.pop() {
                for &next in &alias_edges[&member] {
                    if visited_aliases.insert(next) {
                        members.insert(next);
                        pending.push(next);
                    }
                }
            }
            let shapes = members.iter().map(|member| Some((*member, producers.get(member)?.result_tree_shape()?)))
                .collect::<Option<Vec<_>>>()?;
            if shapes.iter().all(|(_, shape)| *shape == shapes[0].1) { continue; }
            let Some((joined, projections)) =
                crate::scalar::control::projected_tree::unify_receipt_alternatives(shapes)
            else {
                incompatible_aliases.extend(members);
                continue;
            };
            let joined = std::sync::Arc::new(joined);
            alias_shapes.extend(members.into_iter().map(|member| (member, joined.clone())));
            alias_projections.extend(projections);
        }
        let uses = IndexedTreeCallableCensus::collect(&reservations, &module_at, &declarations,
            calls.modules.iter().filter_map(|module| Some(&module.as_ref().ok()?.initialization)), Some(&module_aliases), Some(&body_alias_writes))?;
        let generic_arguments = |site| self.exact_tree_generic_arguments(
            site, project, &reservations, &uses, &declarations, &module_at);
        let mut generic_sites = BTreeMap::new();
        let mut reverse = BTreeMap::<BodyKey, BTreeMap<usize, BTreeSet<Producer>>>::new();
        let mut selected_receivers = BTreeMap::<(BodyKey, usize), BTreeSet<Producer>>::new();
        let mut edges = BTreeMap::<Producer, BTreeSet<BodyKey>>::new();
        let mut forward_edges = BTreeMap::<Producer, BTreeSet<Producer>>::new();
        let mut invalid = incompatible_aliases;
        for (&body, calls) in inline_calls {
            if reservations.bodies.get(&body) != Some(&true) { return None; }
            let caller = self.function_result(body.0, body.1, body.2)?;
            for &occurrence in calls.calls.keys() {
                let exact = OccurrenceOrdinal(occurrence);
                let point = caller.cfg.primary_call_point(exact)?;
                if !matches!(&caller.cfg.points.get(point.0)?.kind, CfgPointKind::Call {
                    output: 0, target: ResolvedCallTarget::LocalCallable(_), .. })
                    || !caller.proof_points.indexed_tree_call_receivers.values().any(|(call, ordinal, _)|
                        *call == point && *ordinal == exact)
                { return None; }
                let producer = Producer::Inline(body, occurrence);
                if !reverse.entry(body).or_default().entry(occurrence).or_default().insert(producer) { return None; }
                edges.entry(producer).or_default().insert(body);
            }
        }
        for &producer in producers.keys() {
            let Named(body, variant) = producer else { return None; };
            let identity = (body.0, body.1);
            if uses.declaration_escapes.contains(&identity) || uses.exact_external_uses.contains(&body) {
                invalid.insert(producer);
            }
            let Some(receivers) = uses.consumers.get(&body) else { invalid.insert(producer); continue; };
            for site in receivers {
                let exact_ordinary = reservations.bodies.get(&site.body) == Some(&true);
                if variant.is_some() {
                    let cfg = self.reference_cfg(site.body.0, site.body.1, site.body.2)?;
                    let point = cfg.primary_call_point(site.occurrence)?;
                    let selected = match selected_receivers.entry((site.body, site.occurrence.0)) {
                        std::collections::btree_map::Entry::Occupied(row) => row.into_mut(),
                        std::collections::btree_map::Entry::Vacant(row) => {
                            let selected = if exact_ordinary {
                                BTreeSet::from([exact_producer(cfg, point)?])
                            } else {
                                let actual = generic_sites.entry(site.body).or_insert_with(|| generic_arguments(site.body));
                                let Some(actual) = actual else { invalid.insert(producer); continue; };
                                let ScalarItem::Function(template) = project.modules.get(site.body.0)?.items.get(site.body.1)?
                                    else { return None; };
                                let CfgPointKind::Call { expression: ScalarExpression::Call { type_arguments, .. }, .. }
                                    = &cfg.points.get(point.0)?.kind else { return None; };
                                let names = variants.get(&body)?;
                                actual.iter().map(|args| {
                                    let substitutions = template.generic_parameters.iter().zip(args)
                                        .map(|(formal, actual)| (formal.name.clone(), actual.clone())).collect();
                                    let chosen = type_arguments.iter().map(|argument|
                                        scalar_type_identity(&crate::scalar::substitute_type(&argument.ty, &substitutions)))
                                        .collect::<Vec<_>>();
                                    Some(Named(body, Some(*names.get(&chosen)?)))
                                }).collect::<Option<BTreeSet<_>>>()?
                            };
                            row.insert(selected)
                        }
                    };
                    if !selected.contains(&producer) { continue; }
                }
                let consumer_closed = site.closed || (variant.is_some() && exact_ordinary);
                let wrapper = Named(site.body, None);
                if consumer_closed && forward_source.get(&wrapper).and_then(|sources| sources.get(&site.occurrence.0)) == Some(&producer) {
                    forward_edges.entry(producer).or_default().insert(wrapper);
                    forward_edges.entry(wrapper).or_default().insert(producer);
                    continue;
                }
                let generic = !consumer_closed
                    && generic_sites.entry(site.body).or_insert_with(|| generic_arguments(site.body)).is_some();
                if (!consumer_closed && !generic) || site.body == body || producers.contains_key(&wrapper) {
                    invalid.insert(producer);
                }
                if !reverse.entry(site.body).or_default().entry(site.occurrence.0).or_default().insert(producer) {
                    return None;
                }
                edges.entry(producer).or_default().insert(site.body);
            }
        }
        // A caller can hand one or more exact local trees to a final
        // private owner. Connect every candidate caller to the same
        // component so a shared callee never receives a partial ABI.
        let mut handoff_uses = BTreeMap::<BodyKey, BTreeMap<usize, (BodyKey, CfgPointId)>>::new();
        let mut targets_to_callers = BTreeMap::<BodyKey, BTreeSet<BodyKey>>::new();
        for (&site @ (module, item, arm), &monomorphic) in &reservations.bodies {
            if !monomorphic || generic_sites.get(&site).is_some_and(Option::is_some) { continue; }
            let input = module_at(module)?;
            let sites = input.calls.function_body(item, arm)?;
            let Some(cfg) = self.reference_cfg(module, item, arm) else { continue; };
            let Some(facts) = self.callable_point_facts(module, item, arm) else { continue; };
            let candidates = sites.call_occurrences.iter().filter_map(|call| {
                let point = cfg.primary_call_point(call.ordinal)?;
                let target = target_body(&declarations, cfg, point)?;
                if reservations.bodies.get(&target) != Some(&true)
                    || !self.function_result(target.0, target.1, target.2)
                        .is_some_and(|target| !target.proof_points.indexed_tree_formals.is_empty())
                    || !crate::scalar::control::projected_extents::ProjectedExtents::nominates_indexed_tree_handoff(cfg, facts, point)
                { return None; }
                Some((target, call.ordinal, point))
            });
            for (target, call, point) in candidates {
                if handoff_uses.entry(site).or_default().insert(call.0, (target, point)).is_some() { return None; }
                targets_to_callers.entry(target).or_default().insert(site);
            }
        }
        let mut seen = BTreeSet::new();
        let inline_producers = inline_calls.iter().flat_map(|(&body, calls)| calls.calls.keys().map(move |&ordinal|
            Producer::Inline(body, ordinal)));
        for start in producers.keys().copied().chain(inline_producers) {
            if !seen.insert(start) { continue; }
            let mut next = vec![start];
            let mut cohort = vec![start];
            let mut receivers = BTreeSet::new();
            let mut formal_targets = BTreeSet::new();
            let mut pending_targets = Vec::new();
            loop {
                if let Some(producer) = next.pop() {
                    for &neighbor in forward_edges.get(&producer).into_iter().flatten() {
                        if seen.insert(neighbor) { cohort.push(neighbor); next.push(neighbor); }
                    }
                    for &site in edges.get(&producer).into_iter().flatten() {
                        if !receivers.insert(site) { continue; }
                        for &neighbor in reverse.get(&site)?.values().flatten() {
                            if seen.insert(neighbor) { cohort.push(neighbor); next.push(neighbor); }
                        }
                        pending_targets.extend(handoff_uses.get(&site).into_iter()
                            .flat_map(|calls| calls.values()).map(|(target, _)| *target));
                    }
                } else if let Some(target) = pending_targets.pop() {
                    if !formal_targets.insert(target) { continue; }
                    pending_targets.extend(handoff_uses.get(&target).into_iter()
                        .flat_map(|calls| calls.values()).map(|(next, _)| *next));
                    for &caller in targets_to_callers.get(&target)? {
                        for &neighbor in reverse.get(&caller).into_iter().flat_map(|calls| calls.values().flatten()) {
                            if seen.insert(neighbor) { cohort.push(neighbor); next.push(neighbor); }
                        }
                        if targets_to_callers.contains_key(&caller) { pending_targets.push(caller); }
                    }
                } else { break; }
            }
            if receivers.is_empty() || cohort.iter().any(|member| invalid.contains(member)
                || matches!(member, Named(body, None) if plans.projected.contains_key(body)))
                || receivers.iter().any(|site| plans.projected.contains_key(site))
                || formal_targets.iter().any(|target| producers.contains_key(&Named(*target, None))
                    || plans.projected.contains_key(target))
            { continue; }
            let exact_generics = receivers.iter().filter_map(|site|
                Some((*site, generic_sites.get(site)?.as_ref()?.clone()))).collect::<BTreeMap<_, _>>();
            let build_receiver = |site @ (module, item, arm), formals: &BTreeMap<usize, crate::scalar::control::projected_tree::IndexedTreeShape>| {
                let input = module_at(module)?;
                let sites = input.calls.function_body(item, arm)?;
                if !sites.declared_unsafe_calls.is_empty() || !sites.structure.module_storage_uses.is_empty() { return None; }
                let [output] = sites.boundary.root_outputs.as_slice() else { return None; };
                let checked_mode = |ty: &ScalarType| match ty {
                    ScalarType::CheckedReference { mutability, inner } if ordinary_value(inner) => Some(*mutability),
                    _ => None,
                };
                let checked_output = if let Some(mode) = checked_mode(&output.ty) {
                    let root = sites.structure.blocks.get(sites.structure.root.0)?;
                    let mut outputs = root.final_outputs();
                    let slot = outputs.next().filter(|output| output.output == 0)?;
                    if outputs.next().is_some() { return None; }
                    let ScalarType::CheckedReference { inner, .. } = &output.ty else { return None; };
                    Some((slot.expression, inner.as_ref(), mode))
                } else if ordinary_value(&output.ty) { None }
                else { return None; };
                let selected: BTreeMap<_, _> = reverse.get(&site).into_iter().flat_map(|calls| calls.iter()).map(|(&call, options)| {
                    let mut options = options.iter();
                    let only = options.next()?;
                    let shape = inline_shape(*only).or_else(|| alias_shapes.get(only).map(|shape| shape.as_ref())).or_else(|| producers.get(only)?.result_tree_shape())?;
                    if let Some(alternative) = options.next() {
                        let ordinal = OccurrenceOrdinal(call);
                        let occurrence = sites.call_occurrences.iter().find(|site| site.ordinal == ordinal)?;
                        let ResolvedCallTarget::ModuleCallable { source, declaration_span, .. } =
                            &sites.sites.get(occurrence.site)?.target else { return None; };
                        if !module_aliases.contains_key(&SourceSpan::new(source.clone(), *declaration_span))
                            || std::iter::once(alternative).chain(options)
                                .any(|choice| alias_shapes.get(choice).map(|shape| shape.as_ref()).or_else(|| producers.get(choice)?.result_tree_shape()) != Some(shape))
                        { return None; }
                    }
                    Some((call, shape))
                }).collect::<Option<_>>()?;
                let query = self.projected_array_extents(module, item, arm)?;
                let mut handoffs = BTreeMap::new();
                let mut checked_uses = BTreeSet::new();
                let mut checked_handoffs = BTreeMap::new();
                let mut checked_targets = BTreeMap::new();
                for (&call, &(target, point)) in handoff_uses.get(&site).into_iter().flat_map(|calls| calls.iter()) {
                    let target_sites = module_at(target.0)?.calls.function_body(target.1, target.2)?;
                    if let [output] = target_sites.boundary.root_outputs.as_slice() {
                        if let Some(mode) = checked_mode(&output.ty) {
                            if checked_handoffs.insert(point, call).is_some() || checked_targets.insert(call, (target, mode)).is_some()
                            { return None; }
                        }
                    }
                    handoffs.insert(call, point);
                }
                let caller_result = self.function_result(module, item, arm)?;
                let mut inline_handoffs = BTreeMap::new();
                if !checked_handoffs.is_empty() {
                    if let Some(inline) = checked_inline_calls.get(&site) {
                        for &call in inline.calls.keys() {
                            let point = caller_result.cfg.primary_call_point(OccurrenceOrdinal(call))?;
                            if !matches!(&caller_result.cfg.points.get(point.0)?.kind, CfgPointKind::Call {
                                target: ResolvedCallTarget::LocalCallable(_), output: 0, ..
                            }) || checked_handoffs.insert(point, call).is_some()
                                || inline_handoffs.insert(call, point).is_some()
                            { return None; }
                        }
                    }
                }
                let mut extra_generic = BTreeMap::new();
                if !inline_handoffs.is_empty() {
                    // These calls cannot receive, move or lend the tracked
                    // tree. This static nomination only covers independent
                    // effects; the ABI must still be authorized later by
                    // the actually prepared concrete checked instance.
                    for site in &sites.call_occurrences {
                        let occurrence = site.ordinal;
                        let Some(point) = caller_result.cfg.primary_call_point(occurrence) else { continue; };
                        let CfgPointKind::Call { expression: ScalarExpression::Call { type_arguments, .. }, output: 0, .. } =
                            &caller_result.cfg.points.get(point.0)?.kind else { continue; };
                        if type_arguments.is_empty() { continue; }
                        let Some(target) = target_body(&declarations, &caller_result.cfg, point) else { continue; };
                        let Some(target_module) = module_at(target.0) else { continue; };
                        let Some(ScalarItem::Function(function)) = target_module.items.get(target.1) else { continue; };
                        if target.2.is_some() || function.body.unsafe_context || function.generic_parameters.is_empty()
                            || !crate::scalar::typecheck::is_module_private_name(&function.name)
                        { continue; }
                        let signature = sites.checked_call_signatures.get(&occurrence)?;
                        if !signature.parameters.iter().all(|ty| passive_checked_relay_argument(project, ty))
                            || !matches!(signature.outputs.outputs.as_slice(), [output] if checked_mode(&output.ty).is_some())
                        { continue; }
                        if checked_handoffs.insert(point, occurrence.0).is_some()
                            || extra_generic.insert(occurrence.0, point).is_some() { return None; }
                    }
                }
                let mut independent = BTreeMap::new();
                let mut selected_inline = false;
                let checked_forward = checked_output.and_then(|(ordinal, _, mode)| {
                    if inline_handoffs.is_empty() {
                        return query.checked_forward_leaves_for_mode(ordinal, &checked_handoffs, mode);
                    }
                    let (mut calls, absent, output) = query.checked_forward_leaves_with_absence(
                        ordinal, &checked_handoffs, mode, true)?;
                    for &call in &calls {
                        if let Some(&point) = inline_handoffs.get(&call) {
                            independent.insert(call, point);
                            selected_inline = true;
                        } else if let Some(&point) = extra_generic.get(&call) {
                            independent.insert(call, point);
                        }
                    }
                    calls.retain(|call| !independent.contains_key(call));
                    (!calls.is_empty() && (selected_inline || absent.is_empty() && independent.is_empty())).then_some((calls, output))
                });
                if checked_forward.is_none() { independent.clear(); selected_inline = false; }
                if !checked_targets.is_empty() {
                    let caller = self.function_result(module, item, arm)?;
                    let body = Body { facts: Some(&caller.aggregate), cfg: &caller.cfg, sites, source: input.source,
                        is_monomorphic: true, supports_input_result: false };
                    for (call, (target, mode)) in checked_targets {
                        if checked_forward.as_ref().is_some_and(|(forwarding, _)| forwarding.contains(&call)) { continue; }
                        let (_, reads) = checked_projected_receiver_uses(&body, OccurrenceOrdinal(call), target, &declarations, mode)?;
                        checked_uses.extend(reads);
                    }
                }
                let empty = BTreeSet::new();
                let table_operations = inline_calls.get(&site).map_or(&empty, |uses| &uses.table_operations);
                let inline_operations = selected_inline.then(||
                    checked_inline_calls.get(&site).map(|uses| &uses.table_operations)).flatten();
                let selected_aliases: HashSet<_> = sites.call_occurrences.iter()
                    .filter(|call| selected.contains_key(&call.ordinal.0))
                    .filter_map(|call| match &sites.sites.get(call.site)?.target {
                        ResolvedCallTarget::ModuleCallable { source, declaration_span, .. } =>
                            Some(SourceSpan::new(source.clone(), *declaration_span)),
                        _ => None,
                    }).collect();
                let mut alias_effect_calls = BTreeSet::new();
                for call in &sites.call_occurrences {
                    let Some(point) = caller_result.cfg.primary_call_point(call.ordinal) else { continue; };
                    let Some(target) = target_body(&declarations, &caller_result.cfg, point) else { continue; };
                    let Some(effects) = alias_installers.get(&target) else { continue; };
                    if effects.is_empty() || !effects.iter().all(|alias| selected_aliases.contains(*alias)) { continue; }
                    let Some(signature) = sites.checked_call_signatures.get(&call.ordinal) else { continue; };
                    if !signature.parameters.iter().all(ordinary_value)
                        || !matches!(signature.outputs.outputs.as_slice(), [output] if output.ty == ScalarType::Unit)
                    { continue; }
                    alias_effect_calls.insert(point);
                }
                query.indexed_tree_receiver(&selected, formals, sites.structure.root.0, &handoffs,
                    table_operations.iter().chain(inline_operations.into_iter().flatten()),
                    checked_output, checked_forward, &checked_uses, &independent, &alias_effect_calls, selected_inline)
            };
            let body_plans = receivers.iter().filter(|site| !exact_generics.contains_key(site) && !formal_targets.contains(site))
                .map(|&site| Some((site, build_receiver(site, &BTreeMap::new())?))).collect::<Option<BTreeMap<_, _>>>();
            let Some(mut body_plans) = body_plans else { continue; };
            let formal_plans = (|| {
                let mut pending = BTreeMap::new();
                let mut dependents = BTreeMap::<BodyKey, BTreeSet<BodyKey>>::new();
                let mut ready = Vec::new();
                for &target @ (module, item, _) in &formal_targets {
                    if uses.declaration_escapes.contains(&(module, item)) || uses.exact_external_uses.contains(&target)
                        || exact_generics.contains_key(&target)
                    { return None; }
                    let callers = uses.consumers.get(&target)?;
                    let mut sources = BTreeSet::new();
                    let mut occurrences = BTreeSet::new();
                    for caller in callers {
                        if !caller.closed || handoff_uses.get(&caller.body)?.get(&caller.occurrence.0)?.0 != target
                            || !occurrences.insert((caller.body, caller.occurrence.0))
                        { return None; }
                        sources.insert(caller.body);
                    }
                    if sources.is_empty() { return None; }
                    let mut count = 0usize;
                    for source in sources {
                        if formal_targets.contains(&source) {
                            dependents.entry(source).or_default().insert(target);
                            count += 1;
                        } else if !body_plans.contains_key(&source) { return None; }
                    }
                    if count == 0 { ready.push(target); }
                    pending.insert(target, count);
                }
                let mut finalized = BTreeMap::<BodyKey, _>::new();
                while let Some(target @ (module, item, arm)) = ready.pop() {
                    let target_query = self.projected_array_extents(module, item, arm)?;
                    let callers = uses.consumers.get(&target)?;
                    use crate::scalar::control::projected_tree::{IndexedTreeAbiProjection, IndexedTreeShape, unify_receipt_alternatives};
                    type ActualCaller = (BodyKey, usize);
                    let mut lanes = BTreeMap::<usize, BTreeMap<ActualCaller, IndexedTreeShape>>::new();
                    let mut expected_formals: Option<BTreeSet<usize>> = None;
                    for caller in callers {
                        let from = finalized.get(&caller.body).or_else(|| body_plans.get(&caller.body))?;
                        let handoff = from.tree_handoffs.get(&caller.occurrence.0)?;
                        let source = self.projected_array_extents(caller.body.0, caller.body.1, caller.body.2)?;
                        let selected = source.indexed_handoff_shapes(handoff, &target_query)?;
                        let slots = selected.keys().copied().collect::<BTreeSet<_>>();
                        if expected_formals.as_ref().is_some_and(|expected| expected != &slots) { return None; }
                        expected_formals = Some(slots);
                        for (formal, incoming) in selected {
                            if lanes.entry(formal).or_default().insert((caller.body, caller.occurrence.0), incoming).is_some() { return None; }
                        }
                    }
                    let mut common = BTreeMap::new();
                    let mut projections = BTreeMap::<usize, BTreeMap<ActualCaller, IndexedTreeAbiProjection>>::new();
                    for (formal, members) in lanes {
                        let mut shapes = members.values();
                        let mut unified = shapes.next()?.clone();
                        if !shapes.all(|shape| unified.join_handoff_presence(shape).is_some()) {
                            let (shape, mapping) = unify_receipt_alternatives(members.iter().map(|(body, shape)| (*body, shape)))?;
                            unified = shape;
                            projections.insert(formal, mapping);
                        }
                        common.insert(formal, unified);
                    }
                    let plan = build_receiver(target, &common)?;
                    for caller in callers {
                        let from = if formal_targets.contains(&caller.body) {
                            finalized.get_mut(&caller.body)?
                        } else { body_plans.get_mut(&caller.body)? };
                        let handoff = from.tree_handoffs.get_mut(&caller.occurrence.0)?;
                        for (&formal, lane) in &mut handoff.lanes {
                            if let Some(projection) = projections.get(&formal) {
                                lane.cohort_projection = Some(projection.get(&(caller.body, caller.occurrence.0))?.clone());
                            } else {
                                lane.cohort_conditions = common.get(&formal)?.nodes.iter().enumerate().filter_map(|(index, node)|
                                    (node.presence == crate::scalar::control::IndexedChildPresence::Conditional).then_some(index)).collect();
                            }
                        }
                    }
                    if finalized.insert(target, plan).is_some() { return None; }
                    for dependent in dependents.remove(&target).into_iter().flatten() {
                        let count = pending.get_mut(&dependent)?;
                        *count = count.checked_sub(1)?;
                        if *count == 0 { ready.push(dependent); }
                    }
                }
                (finalized.len() == formal_targets.len()).then_some(finalized)
            })();
            if let Some(formal_plans) = formal_plans {
                for (&(module, item, arm), plan) in &body_plans {
                    let sites = module_at(module)?.calls.function_body(item, arm)?;
                    for call in &sites.call_occurrences {
                        if !plan.received_trees.contains_key(&call.ordinal.0) { continue; }
                        let ResolvedCallTarget::ModuleCallable { source, declaration_span, .. } =
                            &sites.sites.get(call.site)?.target else { continue; };
                        let alias = SourceSpan::new(source.clone(), *declaration_span);
                        if let Some(family) = module_aliases.get(&alias) {
                            plans.module_tree_aliases.entry(alias).or_insert_with(|| {
                                let mut targets = vec![family.initial.clone()];
                                for (target, _) in &family.sources {
                                    if !targets.contains(target) { targets.push(target.clone()); }
                                }
                                targets
                            });
                        }
                    }
                }
                for member in cohort {
                    match member {
                        Named(body, Some(index)) => { plans.generic_tree_producers.insert((body, index)); }
                        Named(body, None) => {
                            let mut plan = producers[&member].clone();
                            if let Some(projection) = alias_projections.get(&member) {
                                plan.inline_tree_abi = Some(projection.clone());
                            }
                            if let Some(forward) = plan.forwarded_tree.as_mut() {
                                for (&call, upstream) in forward_source.get(&member)? {
                                    let actual = producers.get(upstream)?.result_tree_shape()?;
                                    let mapping = crate::scalar::control::projected_tree::IndexedTreeForwardAbi::between(
                                        actual, alias_projections.get(upstream),
                                        forward.branch_projections.get(&call), alias_projections.get(&member),
                                    )?;
                                    if let Some(mapping) = mapping { forward.remaps.insert(call, mapping); }
                                }
                            }
                            plans.projected.insert(body, plan);
                        }
                        Producer::Inline(_, _) => {}
                    }
                }
                plans.projected.extend(body_plans);
                plans.projected.extend(formal_plans);
                plans.generic_tree_receivers.extend(exact_generics);
            }
        }
        Some(())
    }

    pub(in crate::scalar) fn finalize_private_runtime_reads(
        &self, project: &ScalarProject, calls: &ProjectCallSiteResults, checked_access: bool,
        projected_owners: bool, concrete_tree_producers: &ConcreteTreeProductions,
        inline_calls: &crate::scalar::anonymous_callable::InlineTreeCalls,
        checked_inline_calls: &crate::scalar::anonymous_callable::InlineCheckedCalls,
    ) -> (PrivateRuntimeReadPlans, Vec<ReferenceAnalysisError>) {
        let mut plans = PrivateRuntimeReadPlans::default();
        if self.pending_runtime_reads.is_empty() && inline_calls.is_empty() { return (plans, Vec::new()); }
        let pending: BTreeMap<BodyKey, Vec<_>> = self.pending_runtime_reads.iter().filter_map(|&(module, item)| {
            let cfg = self.reference_cfg(module, item, None)?;
            let reads: Vec<_> = cfg.runtime_array_read_sites.iter().filter_map(|(&point, site)| {
                let (parameter, binding) = cfg.pending_runtime_array_formal(point)?;
                Some((point, site.occurrence, parameter, binding.declaration_span))
            }).collect();
            (!reads.is_empty()).then_some(((module, item, None), reads))
        }).collect();
        let pending_writes: BTreeMap<BodyKey, _> = self.pending_runtime_reads.iter().filter_map(|&(module, item)| {
            let stores = &self.function_result(module, item, None)?.proof_points.private_runtime_formal_stores;
            (!stores.is_empty()).then_some(((module, item, None), stores))
        }).collect();
        let pending_borrows: BTreeMap<BodyKey, _> = self.pending_runtime_reads.iter().filter_map(|&(module, item)| {
            let result = self.function_result(module, item, None)?;
            let borrows = &result.proof_points.private_runtime_formal_copy_borrows;
            (!borrows.is_empty()).then_some(((module, item, None), (result, borrows)))
        }).collect();
        if projected_owners && checked_access && self.errors.is_empty() {
            let _ = self.seal_indexed_tree_result_cohorts(project, calls, &mut plans, concrete_tree_producers, inline_calls, checked_inline_calls);
        }
        if pending.is_empty() && pending_writes.is_empty() && pending_borrows.is_empty() {
            let mut errors = Vec::new();
            self.validate_deferred_indexed_ownership(&plans, &mut errors);
            return (plans, errors);
        }
        let module_at = |module: usize| {
            let row = project.modules.get(module)?;
            let sites = calls.modules.get(module)?.as_ref().ok()?;
            Some(ModuleInput { source: &row.source, items: &row.items, structs: &row.structs, calls: sites })
        };
        let mut census = OrdinaryCohorts {
            allow_disjoint_scalar_local_calls: true,
            allow_authored_transport_candidates: projected_owners,
            ..OrdinaryCohorts::default()
        };
        let mut reservations = AggregateReservations::default();
        let mut declarations = HashMap::new();
        let mut routes = BTreeMap::new();
        let mut possible_relays = Vec::new();
        let mut exclusive_edges = BTreeMap::new();
        let function = |module: usize, item: usize| match project.modules.get(module)?.items.get(item)? {
            ScalarItem::Function(function) => Some(function),
            _ => None,
        };
        let normal = |function: &ScalarFunction| function.generic_parameters.is_empty()
            && function.overload_arms.is_empty();
        if checked_access && self.errors.is_empty() {
            for (module, row) in project.modules.iter().enumerate() {
                reservations.modules.push(module);
                for (item, entry) in row.items.iter().enumerate() {
                    let ScalarItem::Function(function) = entry else { continue };
                    declarations.insert((&row.source, function.name_span), (module, item));
                    let key = (module, item, None);
                    reservations.bodies.insert(key, normal(function));
                    if !pending.contains_key(&key) && private_runtime_read_declaration(function) {
                        let relay = (|| {
                            let cfg = self.reference_cfg(module, item, None)?;
                            let sites = module_at(module)?.calls.function_body(item, None)?;
                            let (formal, call, point) = private_shared_index_forward(cfg, sites, function)?;
                            Some((key, cfg, formal, call, point))
                        })();
                        possible_relays.extend(relay);
                    }
                    for (arm, declaration) in function.overload_arms.iter().enumerate() {
                        reservations.bodies.insert((module, item, Some(arm)), projected_owners && normal(declaration));
                    }
                }
            }
            for (&key @ (module, item, arm), reads) in &pending {
                let Some(function) = function(module, item) else { continue };
                if arm.is_none() && private_runtime_read_declaration(function)
                    && reads.iter().all(|(_, _, parameter, formal)| *parameter == 0 && *formal == reads[0].3)
                {
                    let Some(cfg) = self.reference_cfg(module, item, arm) else { continue };
                    let allowed: HashSet<_> = reads.iter().filter_map(|(point, ..)| match cfg.points[point.0].kind {
                        CfgPointKind::ReadPlace { pointer_point, .. } => pointer_point,
                        _ => None,
                    }).collect();
                    let formal = reads[0].3;
                    if cfg.points.iter().all(|point| match &point.kind {
                        CfgPointKind::Read { binding } if binding.declaration_span == formal => allowed.contains(&point.id),
                        CfgPointKind::Assign { target, .. } => target.binding.declaration_span != formal,
                        CfgPointKind::Borrow { place, .. } => place.binding.declaration_span != formal,
                        CfgPointKind::Move { owner, .. } => owner.declaration_span != formal,
                        CfgPointKind::AssignThrough { candidates, .. } | CfgPointKind::Invalidate { candidates, .. }
                        | CfgPointKind::Release { target: ReleaseTarget::Checked { candidates, .. } } =>
                            !candidates.iter().any(|target| target.place.binding.declaration_span == formal),
                        _ => true,
                    }) {
                        census.transport_uses.insert(key, Some(Vec::new()));
                        routes.insert(key, PrivateRuntimeAccessRoute::Read(formal));
                    }
                }
            }
            for (&key @ (module, item, _), &(result, borrows)) in &pending_borrows {
                let Some(function) = function(module, item) else { continue; };
                let ScalarType::Callable { parameters, outputs } = &function.signature else { continue; };
                let [site] = borrows.as_slice() else { continue; };
                let child_store = private_runtime_copy_child_store_signature(parameters, &outputs.outputs);
                let child_return = projected_owners && private_runtime_copy_return_signature(parameters, &outputs.outputs);
                let generic_return = child_return && projected_generic_copy_returner(function);
                if function.body.unsafe_context || routes.contains_key(&key)
                    || !result.proof_points.raw_address_exposures.is_empty()
                    || (!generic_return && !(normal(function)
                        && crate::scalar::typecheck::is_module_private_name(&function.name)))
                    || !(child_return || child_store || (private_runtime_read_declaration(function)
                        && private_runtime_copy_read_signature(parameters, &outputs.outputs)))
                { continue; }
                let proof = if child_return { closed_private_copy_field_return(function, result, site) }
                    else { closed_private_copy_field_borrow(function, result, site, child_store) };
                let Some(formal) = proof else { continue; };
                routes.insert(key, if child_store { PrivateRuntimeAccessRoute::ChildStore(formal) }
                    else { PrivateRuntimeAccessRoute::Borrow(formal) });
                census.transport_uses.insert(key, Some(Vec::new()));
            }
            for (&key @ (module, item, arm), stores) in &pending_writes {
                let Some(function) = function(module, item) else { continue };
                let ScalarType::Callable { parameters, outputs } = &function.signature else { continue };
                let sealed_generic = projected_owners && projected_generic_writer_candidate(function);
                if arm.is_some() || !(sealed_generic || (normal(function)
                    && crate::scalar::typecheck::is_module_private_name(&function.name)))
                    || !(sealed_generic || private_runtime_write_signature(parameters, &outputs.outputs)
                        || private_runtime_copy_write_signature(parameters, &outputs.outputs))
                { continue; }
                let Some(result) = self.function_result(module, item, arm) else { continue };
                let Some(sites) = module_at(module).and_then(|input| input.calls.function_body(item, arm)) else { continue; };
                if !sites.declared_unsafe_calls.is_empty() || !result.proof_points.raw_address_exposures.is_empty() {
                    continue;
                }
                let Some(formal) = sites.boundary.parameters.first().map(|slot| slot.span) else { continue; };
                if sealed_generic && !private_runtime_write_signature(parameters, &outputs.outputs) {
                    // The template only supplies a nomination and call
                    // census. Do not reuse symbolic store flow for codegen.
                    routes.insert(key, PrivateRuntimeAccessRoute::Write(formal));
                    census.transport_uses.insert(key, Some(Vec::new()));
                    continue;
                }
                let cfg = &result.cfg;
                let copy = private_runtime_copy_write_signature(parameters, &outputs.outputs);
                let field_stores = &result.proof_points.private_runtime_formal_copy_stores;
                let Some(allowed) = stores.keys().map(|&site| {
                    let field = field_stores.get(&site).map(|(_, field)| field);
                    if copy != field.is_some() { return None; }
                    exclusive_runtime_store_origin(cfg, site, formal, field)
                }).collect::<Option<HashSet<_>>>() else { continue; };
                if cfg.points.iter().all(|point| match &point.kind {
                    CfgPointKind::Read { binding } if binding.declaration_span == formal => allowed.contains(&point.id),
                    CfgPointKind::Assign { target, .. } => target.binding.declaration_span != formal,
                    CfgPointKind::Borrow { place, .. } => place.binding.declaration_span != formal,
                    CfgPointKind::Move { owner, .. } => owner.declaration_span != formal,
                    CfgPointKind::AssignThrough { candidates, .. } => stores.contains_key(&point.id)
                        || !candidates.iter().any(|target| target.place.binding.declaration_span == formal),
                    CfgPointKind::Invalidate { candidates, .. }
                    | CfgPointKind::Release { target: ReleaseTarget::Checked { candidates, .. } } =>
                        !candidates.iter().any(|target| target.place.binding.declaration_span == formal),
                    _ => true,
                }) {
                    routes.insert(key, PrivateRuntimeAccessRoute::Write(formal));
                    census.transport_uses.insert(key, Some(Vec::new()));
                }
            }
            if !routes.is_empty() {
                for (key, cfg, formal, call, point) in possible_relays {
                    let target = target_body(&declarations, cfg, point).filter(|&(module, item, arm)| {
                        let parameters_and_output = |function: &ScalarFunction| match &function.signature {
                            ScalarType::Callable { parameters, outputs } => {
                                match parameters.as_slice() {
                                    [ScalarType::CheckedReference { inner, .. }, ScalarType::U64] =>
                                        Some((scalar_type_identity(inner), outputs.outputs.first()?.ty.clone())),
                                    _ => None,
                                }
                            }
                            _ => None,
                        };
                        arm.is_none()
                            && function(module, item).is_some_and(|callee| private_runtime_read_declaration(callee)
                                && function(key.0, key.1).and_then(parameters_and_output)
                                    == parameters_and_output(callee))
                    });
                    routes.insert(key, PrivateRuntimeAccessRoute::Forward { formal, call, target });
                    census.transport_uses.insert(key, Some(Vec::new()));
                }
                for (&key @ (module, item, arm), &normal) in &reservations.bodies {
                    if !normal || arm.is_some() || routes.contains_key(&key) { continue; }
                    let Some(function) = function(module, item) else { continue };
                    if !crate::scalar::typecheck::is_module_private_name(&function.name) { continue; }
                    let Some(result) = self.function_result(module, item, arm) else { continue };
                    let Some(sites) = module_at(module).and_then(|input| input.calls.function_body(item, arm)) else { continue };
                    let Some((formal, calls)) = exact_exclusive_runtime_relay(
                        &result.cfg, sites, function, &declarations, &result.proof_points,
                        &result.aggregate.conditional_input_regions,
                    ) else { continue };
                    routes.insert(key, PrivateRuntimeAccessRoute::ExclusiveRelay(formal));
                    exclusive_edges.insert(key, calls);
                    census.transport_uses.insert(key, Some(Vec::new()));
                }
                census.census(&reservations, &module_at, &declarations);
            }
        }
        let mut exclusive_root_windows = HashMap::<BodyKey, _>::new();
        let mut immutable_owners = HashMap::<BodyKey, HashSet<ReferenceBindingId>>::new();
        let mut raw_exposures = HashMap::<BodyKey, (bool, HashSet<ReferenceBindingId>)>::new();
        // Indexed once, only after an actual closed-use candidate has been
        // reached. No separate birth map for unrelated ordinary allocators.
        let mut ordinary_births = HashMap::<BodyKey, HashSet<ReferenceBindingId>>::new();
        let mut local_sites = HashMap::new();
        use crate::scalar::control::{EmittableIndexedOwnerBorrow, EmittableProjectedBorrow};
        let mut projected_candidates: BTreeMap<BodyKey, HashMap<usize, (PrivateRuntimePairCall, EmittableProjectedBorrow)>> =
            BTreeMap::new();
        let mut generic_instances: BTreeMap<BodyKey, Vec<Vec<ScalarType>>> = BTreeMap::new();
        for (&target, uses) in &census.transport_uses {
            let Some(uses) = uses.as_ref().filter(|uses| !uses.is_empty()) else { continue };
            let Some(target_function) = function(target.0, target.1) else { continue; };
            let ScalarType::Callable { parameters: target_parameters, outputs: target_outputs } = &target_function.signature else { continue; };
            let generic_access = projected_generic_writer_candidate(target_function)
                || projected_generic_copy_returner(target_function);
            let mut classify = |caller: BodyKey, occurrence: usize, owners: &mut HashMap<BodyKey, HashSet<ReferenceBindingId>>| {
                let input = module_at(caller.0)?;
                let cfg = self.reference_cfg(caller.0, caller.1, caller.2)?;
                let sites = input.calls.function_body(caller.1, caller.2)?;
                let ordinal = OccurrenceOrdinal(occurrence);
                let signature = sites.checked_call_signatures.get(&ordinal)?;
                let child_store = matches!(routes[&target], PrivateRuntimeAccessRoute::ChildStore(_));
                let exclusive_relay = matches!(routes[&target], PrivateRuntimeAccessRoute::ExclusiveRelay(_));
                let mutable = child_store || exclusive_relay || matches!(routes[&target], PrivateRuntimeAccessRoute::Write(_));
                let child_return = matches!(routes[&target], PrivateRuntimeAccessRoute::Borrow(_))
                    && private_runtime_copy_return_signature(&signature.parameters, &signature.outputs.outputs);
                let whole_row = generic_access && private_runtime_whole_row_signature(&signature.parameters, &signature.outputs.outputs);
                let row_policy = if whole_row {
                    let ScalarType::Struct(id) = signature.parameters.get(2)? else { return None; };
                    let lookup = |id: &ScalarStructId| project.modules.iter().find(|module| module.source == id.source)?
                        .structs.iter().find(|row| row.id == *id);
                    if !ordinary_inline_row(signature.parameters.get(2)?, &lookup) { return None; }
                    Some(lookup(id)?.copy_policy)
                } else { None };
                let copy_fields = whole_row || private_runtime_copy_read_signature(&signature.parameters, &signature.outputs.outputs)
                    || private_runtime_copy_write_signature(&signature.parameters, &signature.outputs.outputs)
                    || child_store || child_return;
                // Ordinary callees retain their same-source field seal.
                // Generic callees retype the concrete source and check
                // the original nominal layout before the build can pass.
                if copy_fields && caller.0 != target.0 && !generic_access { return None; }
                let mode = if mutable { ScalarReferenceMutability::Mutable } else { ScalarReferenceMutability::Shared };
                let exact_signature = if child_return {
                    private_runtime_copy_return_signature(&signature.parameters, &signature.outputs.outputs)
                } else if child_store {
                    private_runtime_copy_child_store_signature(&signature.parameters, &signature.outputs.outputs)
                } else if exclusive_relay {
                    exclusive_runtime_relay_signature(&signature.parameters, &signature.outputs.outputs)
                } else if mutable {
                    private_runtime_write_signature(&signature.parameters, &signature.outputs.outputs)
                        || whole_row || private_runtime_copy_write_signature(&signature.parameters, &signature.outputs.outputs)
                } else {
                    private_runtime_read_signature(&signature.parameters, &signature.outputs.outputs)
                        || private_runtime_copy_read_signature(&signature.parameters, &signature.outputs.outputs)
                };
                if !exact_signature
                    || (!generic_access && !signature.parameters.iter().map(scalar_type_identity).eq(target_parameters.iter().map(scalar_type_identity)))
                    || !signature.outputs.outputs.iter().map(|output| &output.ty).eq(target_outputs.outputs.iter().map(|output| &output.ty))
                { return None; }
                let call = cfg.primary_call_point(ordinal)?;
                if target_body(&declarations, cfg, call) != Some(target) { return None; }
                let call_site = cfg.points.get(call.0)?;
                let CfgPointKind::Call { argument_points, expression, .. } = &call_site.kind else { return None };
                if argument_points.len() != signature.parameters.len() { return None; }
                let borrow = argument_points[0];
                let record_variant = |type_arguments: &[crate::scalar::ScalarTypeArgument],
                    generic_instances: &mut BTreeMap<BodyKey, Vec<Vec<ScalarType>>>| -> Option<()> {
                    if generic_access {
                        if type_arguments.len() != target_function.generic_parameters.len() { return None; }
                        let arguments: Vec<_> = type_arguments.iter().map(|argument| argument.ty.clone()).collect();
                        let substitutions = target_function.generic_parameters.iter().zip(&arguments)
                            .map(|(formal, concrete)| (formal.name.clone(), concrete.clone())).collect();
                        if !target_parameters.iter().map(|parameter| scalar_type_identity(
                            &crate::scalar::substitute_type(parameter, &substitutions)))
                            .eq(signature.parameters.iter().map(scalar_type_identity))
                        { return None; }
                        let variants = generic_instances.entry(target).or_default();
                        if !variants.iter().any(|existing|
                            existing.iter().map(scalar_type_identity).eq(arguments.iter().map(scalar_type_identity)))
                        {
                            variants.push(arguments);
                        }
                    }
                    Some(())
                };
                let indexed_call = projected_owners && !exclusive_relay
                    && (child_return || matches!(routes[&target], PrivateRuntimeAccessRoute::Read(_) | PrivateRuntimeAccessRoute::Write(_)));
                let indexed = indexed_call.then(|| self.callable_point_facts(caller.0, caller.1, caller.2)
                    .and_then(|facts| facts.indexed_owner_borrows.get(&borrow))).flatten();
                let whole_reborrow = indexed_call && matches!(&cfg.points.get(borrow.0)?.kind,
                    CfgPointKind::Borrow { place, loan } if loan.parent.is_some()
                        && matches!(place.place, ScalarPlace::Dereference { .. }));
                if mutable || child_return || indexed.is_some() || whole_reborrow {
                    // Borrowing is the first actual. The remaining exact
                    // scalar actuals must neither touch a projected place
                    // nor run a call during the temporary exclusive loan.
                    let points = &cfg.initial_points;
                    if points.get(borrow.0)?.successors.as_slice() != [argument_points.get(1).copied().unwrap_or(call)] {
                        return None;
                    }
                    for (slot, &argument) in argument_points.iter().enumerate().skip(1) {
                        let point = points.get(argument.0)?;
                        let parameter = signature.parameters.get(slot)?;
                        let plain = exact_call_argument_head(sites, ordinal, slot, parameter, point, call_site.scope)?;
                        let next = argument_points.get(slot + 1).copied().unwrap_or(call);
                        if !exact_pure_call_companion(&point.kind, plain)
                            || (whole_row && slot == 2 && !matches!(plain, Some(PlainNameIdentity::Lexical(_))))
                        { return None; }
                        let owning_row = slot == 2 && row_policy == Some(CopyPolicy::Move);
                        if point.successors.as_slice() != [next] {
                            // A scalar enum or storage-only nominal Move
                            // value can consume its own exact lexical slot.
                            let Some(PlainNameIdentity::Lexical(holder)) = plain else { return None; };
                            let [moved] = point.successors.as_slice() else { return None; };
                            let moved = cfg.points.get(moved.0)?;
                            let read = cfg.points.get(argument.0)?;
                            if !(owning_row || (matches!(parameter, ScalarType::Enum(_)) && exclusive_relay))
                                || !exact_call_argument_move(read, moved, holder, parameter)
                                || moved.successors.as_slice() != [next]
                                || [read, moved].into_iter().any(|point|
                                    point.possible_origins.as_ref().is_some_and(|origins| !origins.is_empty()))
                            { return None; }
                        } else if owning_row {
                            return None;
                        }
                    }
                }
                let CfgPointKind::Borrow { place, loan } = &cfg.points.get(borrow.0)?.kind else { return None };
                if whole_reborrow && loan.mode == mode
                    && (matches!((mode, &routes[&target]),
                        (ScalarReferenceMutability::Mutable, PrivateRuntimeAccessRoute::Write(_))
                        | (ScalarReferenceMutability::Shared, PrivateRuntimeAccessRoute::Read(_)))
                        || (child_return && mode == ScalarReferenceMutability::Shared))
                    && matches!(call_site.kind, CfgPointKind::Call { output: 0, .. })
                {
                    let OccurrenceNode::Expression(address) = *sites.structure.edges.get(&(
                        OccurrenceParent::Expression(ordinal), OccurrenceEdge::CallArgument(0)))? else { return None; };
                    let OccurrenceNode::Place(authored) = *sites.structure.edges.get(&(
                        OccurrenceParent::Expression(address), OccurrenceEdge::ExpressionPlace))? else { return None; };
                    let OccurrenceNode::Expression(pointer) = *sites.structure.edges.get(&(
                        OccurrenceParent::Place(authored), OccurrenceEdge::DereferencePointer))? else { return None; };
                    let ScalarExpression::Call { arguments, type_arguments, .. } = expression else { return None; };
                    let declaration = function(caller.0, caller.1)?;
                    let body = match caller.2 {
                        Some(arm) => declaration.overload_arms.get(arm)?, None => declaration,
                    };
                    let ScalarType::Callable { outputs, .. } = &body.signature else { return None; };
                    if !normal(body) || body.body.unsafe_context
                        || !matches!(outputs.outputs.as_slice(), [output] if output.ty == ScalarType::Unit || ordinary_value(&output.ty))
                        || !matches!(arguments.first(), Some(ScalarExpression::CheckedAddress { mutability, place: actual, .. })
                            if *mutability == mode && actual == &place.place)
                        || cfg.points.get(borrow.0)?.source_span.range != sites.occurrences.get(address.0)?.span
                        || !signature.parameters.first().is_some_and(|parameter|
                            matches!(parameter, ScalarType::CheckedReference { inner, .. }
                                if sites.structure.checked_types.places.get(&authored).is_some_and(|actual|
                                    scalar_type_identity(actual) == scalar_type_identity(inner.as_ref()))))
                    { return None; }
                    let (reborrow, indexed) = self.projected_array_extents(caller.0, caller.1, caller.2)?
                        .indexed_call_reborrow(borrow, pointer)?;
                    let result_reads = if child_return { projected_child_result_reads(cfg, borrow, call)? } else { Vec::new() };
                    let retirement = result_reads.last().copied().unwrap_or(call);
                    record_variant(type_arguments, &mut generic_instances)?;
                    let owner = indexed.owner.clone();
                    let field = indexed.field.clone();
                    projected_candidates.entry(caller).or_default().insert(occurrence, (PrivateRuntimePairCall {
                        owner: owner.declaration_span, target, inherited: false,
                        projected: true, phase_root: false, portable_birth: None,
                    }, EmittableProjectedBorrow { owner, field, call: occurrence, place: authored.0,
                        issuance: borrow, invocation: call, retirement, result_reads,
                        indexed: Some(indexed), reborrow: Some(reborrow) }));
                    return None;
                }

                if projected_owners && (indexed.is_some() || (caller.0 == target.0 && (exclusive_relay
                    || (matches!(routes[&target], PrivateRuntimeAccessRoute::Write(_)) && copy_fields)))
                    || generic_access || child_return)
                    && loan.mode == mode && loan.parent.is_none() && (mutable || child_return || indexed.is_some())
                    && loan.origin_place == *place
                {
                    let field = match place.projections.as_slice() {
                        [ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(field))] if indexed.is_none() => Some(field),
                        [prefix @ .., ReferencePlaceProjection::Index(_), ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(field))]
                            if indexed.is_some_and(|receipt| {
                                let pairs = prefix.chunks_exact(2);
                                receipt.owner == place.binding && receipt.field == *field && receipt.mode == mode
                                    && pairs.remainder().is_empty() && pairs.len() == receipt.prefix.len()
                                    && pairs.zip(&receipt.prefix).all(|(pair, step)|
                                        matches!(pair, [ReferencePlaceProjection::Index(_),
                                            ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(actual))]
                                            if actual == &step.field))
                            }) => Some(field),
                        _ => None,
                    };
                    if let Some(field) = field {
                        let OccurrenceNode::Expression(address) = *sites.structure.edges.get(&(
                            OccurrenceParent::Expression(ordinal), OccurrenceEdge::CallArgument(0),
                        ))? else { return None; };
                        let OccurrenceNode::Place(authored) = *sites.structure.edges.get(&(
                            OccurrenceParent::Expression(address), OccurrenceEdge::ExpressionPlace,
                        ))? else { return None; };
                        let ScalarExpression::Call { arguments, type_arguments, .. } = expression else { return None; };
                        if !matches!(arguments.first(), Some(ScalarExpression::CheckedAddress {
                            mutability, place: actual, ..
                        }) if actual == &place.place && *mutability == mode)
                            || cfg.points.get(borrow.0)?.source_span.range != sites.occurrences.get(address.0)?.span
                        { return None; }
                        let declaration = function(caller.0, caller.1)?;
                        let callee = match caller.2 {
                            Some(arm) => declaration.overload_arms.get(arm)?,
                            None => declaration,
                        };
                        let ScalarType::Callable { outputs, .. } = &callee.signature else { return None; };
                        if !normal(callee) || callee.body.unsafe_context
                            || !matches!(outputs.outputs.as_slice(), [output]
                                if output.ty == ScalarType::Unit || (indexed.is_some() && ordinary_value(&output.ty)))
                            || !matches!(place.place, ScalarPlace::Field { ref base, .. }
                                if match base.as_ref() {
                                    ScalarPlace::Name { .. } => indexed.is_none(),
                                    ScalarPlace::Index { .. } => indexed.is_some(),
                                    _ => false,
                                })
                            || !signature.parameters.first().is_some_and(|parameter|
                                matches!(parameter, ScalarType::CheckedReference { inner, .. }
                                    if sites.structure.checked_types.places.get(&authored).is_some_and(|actual|
                                        scalar_type_identity(actual) == scalar_type_identity(inner.as_ref()))))
                        { return None; }
                        let indexed = indexed.map(|receipt| EmittableIndexedOwnerBorrow {
                            owner: receipt.owner.clone(), prefix: receipt.prefix.clone(), row: receipt.row.clone(), field: receipt.field.clone(),
                            element: receipt.element.clone(), address: receipt.address.0, place: receipt.issuance.0,
                            selector: receipt.selector.0, mode: receipt.mode,
                        });
                        let result_reads = if child_return { projected_child_result_reads(cfg, borrow, call)? } else { Vec::new() };
                        let retirement = result_reads.last().copied().unwrap_or(call);
                        record_variant(type_arguments, &mut generic_instances)?;
                        projected_candidates.entry(caller).or_default().insert(occurrence, (PrivateRuntimePairCall {
                            owner: place.binding.declaration_span, target, inherited: false,
                            projected: true, phase_root: false, portable_birth: None,
                        }, EmittableProjectedBorrow { owner: place.binding.clone(), field: field.clone(),
                            call: occurrence, place: authored.0, issuance: borrow, invocation: call, retirement, result_reads, indexed, reborrow: None }));
                        return None;
                    }
                }
                if generic_access || child_return || caller.2.is_some() || loan.mode != mode || loan.parent.is_some()
                    || &loan.origin_place.binding != &place.binding || !place.projections.is_empty()
                    || !matches!(place.place, ScalarPlace::Name { .. })
                { return None; }
                let (eligible_root, phase_root) = if exclusive_relay {
                    let facts = self.callable_point_facts(caller.0, caller.1, caller.2)?;
                    let (windows, opaque, ordered) = exclusive_root_windows.entry(caller)
                        .or_insert_with(|| private_runtime_exclusive_root_windows(cfg, facts));
                    let window = windows.get(&place.binding)?;
                    (window.admits(call, *opaque, *ordered), window.first_effect.is_some() || opaque.is_some())
                } else {
                    let immutable = owners.entry(caller).or_insert_with(|| {
                        let mut remaining: HashSet<_> = cfg.allocations.iter().cloned().collect();
                        for guarded in cfg.guarded_scalar_allocations() { remaining.remove(&guarded.binding); }
                        for point in &cfg.points {
                            match &point.kind {
                                CfgPointKind::Assign { target, .. } if target.projections.is_empty() => {
                                    remaining.remove(&target.binding);
                                }
                                CfgPointKind::AssignThrough { candidates, .. } => {
                                    for target in candidates {
                                        if target.place.projections.is_empty() { remaining.remove(&target.place.binding); }
                                    }
                                }
                                CfgPointKind::Move { owner, place, .. } if place.projections.is_empty() => {
                                    remaining.remove(owner);
                                }
                                CfgPointKind::Release { target: ReleaseTarget::Checked { candidates, .. } }
                                | CfgPointKind::Invalidate { candidates, .. } => {
                                    for target in candidates { remaining.remove(&target.place.binding); }
                                }
                                _ => {}
                            }
                        }
                        remaining
                    });
                    (immutable.contains(&place.binding), false)
                };
                if !exclusive_relay && (mutable || copy_fields) {
                    let facts = self.callable_point_facts(caller.0, caller.1, caller.2)?;
                    let (unknown, exposed) = raw_exposures.entry(caller).or_insert_with(|| {
                        let mut unknown = false;
                        let mut exposed = HashSet::new();
                        for (_, binding) in &facts.raw_address_exposures {
                            if let Some(binding) = binding { exposed.insert(binding.clone()); } else { unknown = true; }
                        }
                        (unknown, exposed)
                    });
                    if *unknown || exposed.contains(&place.binding) { return None; }
                }
                let portable_birth = (!phase_root && project.modules[caller.0].target_layout == ScalarTargetLayout::WASM32
                    && ordinary_births.entry(caller).or_insert_with(|| {
                        let Some(facts) = self.callable_point_facts(caller.0, caller.1, caller.2)
                            else { return HashSet::new(); };
                        facts.definitions.iter().filter_map(|(&(block, item, receiver), definition)| {
                            let BindingDefinition::Allocation { bind } = definition else { return None; };
                            let BlockItemKind::Binding(binding) = &sites.structure.blocks.get(block.0)?.items.get(item)?.kind
                                else { return None; };
                            let BindingInitialization::Allocation { lengths } = &binding.initialization else { return None; };
                            let [declaration] = binding.receivers() else { return None; };
                            let CfgPointKind::Bind { binding: owner } = &cfg.initial_points.get(bind.0)?.kind
                                else { return None; };
                            (receiver == 0 && lengths.len() == 1 && owner.declaration_span == declaration.span
                                && matches!(&declaration.ty, ScalarType::RuntimeArray { element, .. } if ordinary_value(element)))
                                .then(|| owner.clone())
                        }).collect()
                    }).contains(&place.binding)).then_some((call, borrow));
                eligible_root.then_some(PrivateRuntimePairCall {
                    owner: place.binding.declaration_span, target, inherited: false, projected: false, phase_root, portable_birth,
                })
            };
            for &(caller, occurrence) in uses {
                if let Some(site) = classify(caller, occurrence, &mut immutable_owners) {
                    local_sites.insert((caller, occurrence), site);
                }
            }
        }
        let mut certified_projected = BTreeMap::new();
        for (caller, candidates) in projected_candidates {
            let targets: BTreeSet<_> = candidates.values().map(|(site, _)| site.target).collect();
            let mut fields = candidates.values().filter(|(_, origin)| origin.indexed.is_none())
                .map(|(_, origin)| &origin.field).peekable();
            let lanes = if fields.peek().is_none() { BTreeMap::new() }
                else {
                    let Some(lanes) = crate::scalar::static_calls::projected_field_lanes(project, fields)
                        else { continue; };
                    lanes
                };
            let Some(query) = self.projected_array_extents(caller.0, caller.1, caller.2) else { continue; };
            let borrows = candidates.iter().map(|(&call, (_, borrow))| (call, borrow.clone())).collect();
            let Some(source) = function(caller.0, caller.1) else { continue; };
            let body = match caller.2 {
                Some(arm) => &source.overload_arms[arm],
                None => source,
            };
            let closed = match &body.signature {
                ScalarType::Callable { outputs, .. } if matches!(outputs.outputs.as_slice(), [result]
                    if result.ty == ScalarType::Unit) => query.closed_owners(&lanes, borrows),
                ScalarType::Callable { outputs, .. } if matches!(outputs.outputs.as_slice(), [result]
                    if ordinary_value(&result.ty)) => query.closed_plain_scalar_owner_with_borrows(&lanes, &BTreeSet::new(), borrows),
                _ => None,
            };
            let Some(closed) = closed else { continue; };
            certified_projected.insert(caller, (targets, closed));
            for (occurrence, (site, _)) in candidates {
                local_sites.insert((caller, occurrence), site);
            }
        }
        let mut sealed: BTreeSet<_> = closed_descriptor_routes(&census, &routes,
            |key| !exclusive_edges.contains_key(&key), |_, route| match *route {
            PrivateRuntimeAccessRoute::Read(_) | PrivateRuntimeAccessRoute::Write(_) | PrivateRuntimeAccessRoute::Borrow(_)
                | PrivateRuntimeAccessRoute::ChildStore(_) | PrivateRuntimeAccessRoute::ExclusiveRelay(_) => None,
            PrivateRuntimeAccessRoute::Forward { call, target, .. } => Some((call, target)),
        }, |caller, call| local_sites.get(&(caller, call)).map(|site| (site.target, true))).into_iter().collect();
        let mut linked = HashMap::<BodyKey, Vec<BodyKey>>::new();
        let inherited: HashMap<_, _> = exclusive_edges.iter().flat_map(|(&source, calls)|
            calls.iter().map(move |&(call, site)| ((source, call), site))).collect();
        for (&(from, _), site) in &inherited {
            linked.entry(from).or_default().push(site.target);
            linked.entry(site.target).or_default().push(from);
        }
        let mut seen = HashSet::new();
        let mut confirmed_edges = HashSet::new();
        for &start in exclusive_edges.keys() {
            let mut pending = vec![start];
            let mut component = Vec::new();
            let mut eligible = true;
            let mut roots = Vec::new();
            let mut checked_leaf = false;
            while let Some(key) = pending.pop() {
                if !seen.insert(key) { continue; }
                component.push(key);
                match routes.get(&key) {
                    Some(PrivateRuntimeAccessRoute::ExclusiveRelay(_)) => {}
                    Some(PrivateRuntimeAccessRoute::Write(_) | PrivateRuntimeAccessRoute::Read(_)) =>
                        checked_leaf = true,
                    _ => eligible = false,
                }
                if let Some(Some(users)) = census.transport_uses.get(&key) {
                    for &(caller, call) in users {
                        if local_sites.get(&(caller, call)).is_some_and(|site| site.target == key) {
                            roots.push(key);
                        } else {
                            if inherited.get(&(caller, call)).is_some_and(|site| site.target == key) {
                                confirmed_edges.insert((caller, call));
                            } else {
                                eligible = false;
                            }
                        }
                    }
                } else { eligible = false; }
                pending.extend(linked.get(&key).into_iter().flatten().copied());
            }
            if !eligible || !checked_leaf { continue; }
            let mut reached = HashSet::new();
            while let Some(key) = roots.pop() {
                if !reached.insert(key) { continue; }
                for &(ordinal, site) in exclusive_edges.get(&key).into_iter().flatten() {
                    if !confirmed_edges.contains(&(key, ordinal)) {
                        eligible = false;
                    }
                    roots.push(site.target);
                }
            }
            if eligible && reached.len() == component.len() {
                sealed.extend(component);
            }
        }
        // A caller can share the checked pair with several distinct
        // routes, but the caller's descriptor storage and cleanup are one
        // indivisible protocol. A rejected use invalidates every route
        // co-owned by that caller plus its forwarding component. Link the
        // group as a star, then propagate each rejection once; do not
        // repeatedly rescan every occurrence to compute the closure.
        for (&key, route) in &routes {
            if let PrivateRuntimeAccessRoute::Forward { target: Some(target), .. } = *route {
                linked.entry(key).or_default().push(target);
                linked.entry(target).or_default().push(key);
            }
        }
        for (targets, _) in certified_projected.values() {
            if let Some(&first) = targets.first() {
                for &other in targets.iter().skip(1) {
                    linked.entry(first).or_default().push(other);
                    linked.entry(other).or_default().push(first);
                }
            }
        }
        let mut rejected: Vec<_> = routes.keys().copied().filter(|key| !sealed.contains(key)).collect();
        while let Some(key) = rejected.pop() {
            for &dependent in linked.get(&key).into_iter().flatten() {
                if sealed.remove(&dependent) { rejected.push(dependent); }
            }
        }
        plans.projected.extend(certified_projected.into_iter().filter_map(|(caller, (targets, owner))|
            targets.iter().all(|target| sealed.contains(target)).then_some((caller, owner))));
        for target in sealed {
            if let Some(instances) = generic_instances.remove(&target) {
                plans.generic_writers.insert(target, instances);
            }
            let plan = plans.bodies.entry(target).or_default();
            match routes[&target] {
                PrivateRuntimeAccessRoute::Read(formal) => {
                    plan.formal = Some(formal);
                    let cfg = self.reference_cfg(target.0, target.1, target.2).expect("closed private runtime body");
                    for (point, access, _, _) in &pending[&target] {
                        plan.accesses.insert(*access);
                        if let Some((leaf, field)) = cfg.runtime_array_read_sites[point].field.as_ref() {
                            plan.copy_fields.insert(*leaf, (*access, field.clone()));
                        }
                    }
                }
                PrivateRuntimeAccessRoute::Borrow(formal) | PrivateRuntimeAccessRoute::ChildStore(formal) => {
                    plan.formal = Some(formal);
                    plan.copy_child_store = matches!(routes[&target], PrivateRuntimeAccessRoute::ChildStore(_));
                    let site = &pending_borrows[&target].1[0];
                    plan.copy_borrows.insert(site.leaf.0, (site.prefix.0, site.field.clone()));
                }
                PrivateRuntimeAccessRoute::Write(formal) => {
                    plan.formal = Some(formal);
                    let result = self.function_result(target.0, target.1, target.2)
                        .expect("closed private runtime writer");
                    for (point, prefix) in pending_writes[&target] {
                        plan.writes.insert(prefix.0);
                        if let Some((leaf, field)) = result.proof_points.private_runtime_formal_copy_stores.get(point) {
                            plan.copy_writes.insert(leaf.0, (prefix.0, field.clone()));
                        }
                    }
                }
                PrivateRuntimeAccessRoute::ExclusiveRelay(formal) => {
                    plan.formal = Some(formal);
                    plan.exclusive_relay = true;
                    plan.calls.extend(exclusive_edges[&target].iter().copied());
                }
                PrivateRuntimeAccessRoute::Forward { formal, call, target } => {
                    plan.formal = Some(formal);
                    plan.forward = Some(call.0);
                    plan.relay_target = target;
                }
            }
            for &(caller, occurrence) in census.transport_uses[&target].as_ref().expect("complete private read census") {
                if let Some(&site) = local_sites.get(&(caller, occurrence)) {
                    let caller = plans.bodies.entry(caller).or_default();
                    caller.calls.insert(occurrence, site);
                    if !site.projected { caller.owners.insert(site.owner); }
                }
            }
        }
        for (&(module, item, arm), plan) in &mut plans.bodies {
            if let Some(result) = self.function_result(module, item, arm) {
                plan.retained_array_failure = retained_array_failure_receipt(result, plan);
            }
        }
        let mut errors = Vec::new();
        for ((module, item, arm), mut reads) in pending {
            if plans.bodies.get(&(module, item, arm)).is_some_and(|plan| plan.formal.is_some()) { continue; }
            let cfg = self.reference_cfg(module, item, arm).expect("pending checked array body");
            reads.sort_unstable_by_key(|(point, _, _, _)| point.0);
            for (point, _, _, _) in reads {
                errors.push(ReferenceAnalysisError::MissingContext {
                    source_span: cfg.points[point.0].source_span.clone(),
                    reason: ReferenceAnalysisErrorReason::MissingDereferencedArrayExtent,
                });
            }
        }
        for (key, (result, sites)) in pending_borrows {
            if plans.bodies.get(&key).is_some_and(|plan| !plan.copy_borrows.is_empty()) { continue; }
            for site in sites {
                errors.push(ReferenceAnalysisError::MissingContext {
                    source_span: result.cfg.points[site.issuance.0].source_span.clone(),
                    reason: ReferenceAnalysisErrorReason::MissingDereferencedArrayExtent,
                });
            }
        }
        if self.errors.is_empty() {
            for (key @ (module, item, arm), stores) in pending_writes {
                if plans.bodies.get(&key).is_some_and(|plan| !plan.writes.is_empty()) { continue; }
                let cfg = self.reference_cfg(module, item, arm).expect("pending checked array writer");
                let mut sites: Vec<_> = stores.keys().copied().collect();
                sites.sort_unstable_by_key(|point| point.0);
                for point in sites {
                    errors.push(ReferenceAnalysisError::MissingContext {
                        source_span: cfg.points[point.0].source_span.clone(),
                        reason: ReferenceAnalysisErrorReason::MissingDereferencedArrayWriteExtent,
                    });
                }
            }
        }
        self.validate_deferred_indexed_ownership(&plans, &mut errors);
        (plans, errors)
    }
}

pub(in crate::scalar) fn close_installed(
    reservations: &AggregateReservations,
    program: &ScalarProgram,
    calls: &ModuleCallSites,
    facts: &InstalledAggregateFacts,
) -> Result<ClosedAggregates, String> {
    closed_aggregates(
        reservations,
        |module| (module == 0).then_some(ModuleInput { source: &program.source, items: &program.items, structs: &program.structs, calls }),
        |(_, item, arm), function| Some((facts.0.get(&(item, arm)), &function.reference_cfg)),
        std::iter::once(&calls.initialization),
        &BTreeMap::new(), &BTreeMap::new(), &BTreeMap::new(), |_, _, _| None,
    )
}

impl ProjectReferenceResults {
    pub(in crate::scalar) fn closed_aggregates(
        &self,
        project: &ScalarProject,
        calls: &ProjectCallSiteResults,
        reservations: &AggregateReservations,
        enable_projected_returns: bool,
        composed_indexed: &BTreeMap<BodyKey, crate::scalar::control::ClosedProjectedOwner>,
    ) -> Result<ClosedAggregates, String> {
        let mut projected_returns = BTreeMap::new();
        let mut projected_checked_returns = BTreeMap::new();
        if enable_projected_returns && reservations.checked_access {
            for (&key, plan) in composed_indexed {
                if plan.returning.as_ref().is_some_and(|returned| returned.checked_reference) || plan.checked_indexed_alternatives.is_some() {
                    projected_checked_returns.insert(key, plan.clone());
                }
            }
            for (&key @ (module, item, arm), &ordinary) in &reservations.bodies {
                if projected_checked_returns.contains_key(&key) { continue; }
                if !ordinary { continue; }
                let Some(ScalarItem::Function(function)) = project.modules.get(module).and_then(|row| row.items.get(item))
                    else { continue; };
                if !crate::scalar::typecheck::is_module_private_name(&function.name)
                    || !function.generic_parameters.is_empty()
                { continue; }
                let authored = match arm {
                    Some(arm) => function.overload_arms.get(arm),
                    None if function.overload_arms.is_empty() => Some(function),
                    None => None,
                };
                let Some(authored) = authored.filter(|body| !body.body.unsafe_context && body.generic_parameters.is_empty())
                    else { continue; };
                let ScalarType::Callable { parameters, outputs } = &authored.signature else { continue; };
                let [returned] = outputs.outputs.as_slice() else { continue; };
                let array = arm.is_none() && matches!(returned.ty, ScalarType::RuntimeArray { .. })
                    && parameters.as_slice() == [ScalarType::U64];
                let checked = matches!(&returned.ty, ScalarType::CheckedReference { inner, .. }
                    if ordinary_value(inner)) && parameters.iter().all(ordinary_value);
                if !array && !checked { continue; }
                let Some(sites) = calls.modules.get(module).and_then(|sites| sites.as_ref().ok())
                    .and_then(|sites| sites.function_body(item, arm)) else { continue; };
                if !sites.declared_unsafe_calls.is_empty() { continue; }
                let Some(root) = sites.structure.blocks.get(sites.structure.root.0) else { continue; };
                let mut outputs = root.final_outputs();
                let Some(output) = outputs.next().filter(|slot| slot.output == 0) else { continue; };
                if outputs.next().is_some() { continue; }
                let Some(query) = self.projected_array_extents(module, item, arm) else { continue; };
                if checked {
                    let plan = if let Some((_, _, _, field)) = query.checked_returned_backing(output.expression) {
                        crate::scalar::static_calls::projected_fields(project, field)
                            .and_then(|lanes| query.closed_checked_returned_owner(&lanes, output.expression))
                    } else if let ScalarType::CheckedReference { inner, mutability } = &returned.ty {
                        query.closed_indexed_checked_alternatives_for_mode(project, output.expression, inner, *mutability)
                    } else { None };
                    if let Some(plan) = plan { projected_checked_returns.insert(key, plan); }
                } else {
                    let Some(field) = query.detached_return_field(output.expression) else { continue; };
                    let Some(lanes) = crate::scalar::static_calls::projected_fields(project, field) else { continue; };
                    if let Some(plan) = query.closed_returned_owner(&lanes, output.expression) {
                        projected_returns.insert(key, plan);
                    }
                }
            }
        }
        closed_aggregates(
            reservations,
            |module| {
                let row = project.modules.get(module)?;
                let sites = calls.modules.get(module)?.as_ref().ok()?;
                Some(ModuleInput { source: &row.source, items: &row.items, structs: &row.structs, calls: sites })
            },
            |(module, item, arm), _| self.function_result(module, item, arm).map(|result| (Some(&result.aggregate), &result.cfg)),
            reservations.modules.iter().filter_map(|module| calls.modules.get(*module)?.as_ref().ok().map(|module| &module.initialization)),
            &projected_returns, &projected_checked_returns, composed_indexed,
            |(module, item, arm), caller, mode| {
                let exact = self.projected_array_extents(module, item, arm)?;
                exact_conditional_checked_relay_leaves(caller, mode, |output, allowed|
                    exact.checked_forward_leaves_for_mode(output, allowed, mode).map(|(leaves, _)| leaves))
            },
        )
    }
}


#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retained_owner_scalar_projection_is_the_same_authenticated_dispatch() {
        let source = SourceIdentity::new("project".into(), "package".into(), "flow".into(), "r1".into());
        let span = ByteSpan::new(0, 0);
        let point = |id, output, argument| ReferenceFlowPoint {
            id: CfgPointId(id),
            kind: CfgPointKind::Call {
                expression: ScalarExpression::Boolean { value: true, span },
                output, target: ResolvedCallTarget::Core(CoreOperationId::IntExtend),
                argument_points: vec![CfgPointId(argument)],
            },
            source_span: SourceSpan::new(source.clone(), span),
            scope: ReferenceScopeId(0),
            possible_origins: None,
            successors: Vec::new(),
        };
        let primary = CfgPointId(0);
        let result = CfgPointId(2);
        let actual = [point(0, 0, 8), point(1, 0, 9), point(2, 1, 8)];
        let allowed = HashSet::from([primary]);
        let prepared = HashMap::from([(result, primary)]);
        assert!(retained_owner_scalar_projection(&actual, &actual[2], &allowed, &prepared));
        assert!(!retained_owner_scalar_projection(&actual, &point(2, 1, 9), &allowed, &prepared));
        assert!(!retained_owner_scalar_projection(&actual, &actual[2], &allowed, &HashMap::new()));
        assert!(!retained_owner_scalar_projection(&actual, &actual[2], &allowed,
            &HashMap::from([(result, CfgPointId(1))])));
    }

    #[test]
    fn retained_failure_endpoint_requires_original_allocation_on_every_path() {
        let source = SourceIdentity::new("project".into(), "package".into(), "flow".into(), "r1".into());
        let graph = |next: &[&[usize]]| next.iter().enumerate().map(|(id, successors)| ReferenceFlowPoint {
            id: CfgPointId(id),
            kind: CfgPointKind::Join,
            source_span: SourceSpan::new(source.clone(), ByteSpan::new(0, 0)),
            scope: ReferenceScopeId(0),
            possible_origins: None,
            successors: successors.iter().copied().map(CfgPointId).collect(),
        }).collect::<Vec<_>>();
        let actual = graph(&[&[1], &[2, 3], &[], &[4], &[]]);
        assert_eq!(retained_failure_cone(&actual, CfgPointId(1), CfgPointId(4)),
            Some(vec![true, true, false, true, true]));
        let bypass = graph(&[&[1, 3], &[2, 3], &[], &[4], &[]]);
        assert_eq!(retained_failure_cone(&bypass, CfgPointId(1), CfgPointId(4)), None);
    }

    #[test]
    fn private_runtime_tail_projection_accepts_only_primitive_scalar_pairs() {
        let tag = ScalarType::Enum(crate::ScalarEnumId {
            source: SourceIdentity::new("project".into(), "package".into(), "typed".into(), "r1".into()),
            index: 0,
        });
        assert!(ordinary_scalar_tail_pair(&[ScalarType::U64, ScalarType::I32]));
        assert!(!ordinary_scalar_tail_pair(&[ScalarType::U64]));
        assert!(!ordinary_scalar_tail_pair(&[ScalarType::U64, ScalarType::I32, ScalarType::U8]));
        assert!(exclusive_relay_scalar(&tag));
        assert!(!ordinary_scalar_tail_pair(&[ScalarType::U64, tag]));
    }

    #[test]
    fn grouped_extent_excludes_resolved_and_opaque_destructive_effects() {
        let source = SourceIdentity::new("project".into(), "package".into(), "metadata".into(), "r1".into());
        let span = ByteSpan::new(0, 0);
        let root = ReferenceBindingId {
            source: source.clone(), function_span: span, declaration_span: span,
            block_span: span, kind: ReferenceBindingKind::Declared,
        };
        let sibling = ReferenceBindingId { declaration_span: ByteSpan::new(1, 2), ..root.clone() };
        let address_span = SourceSpan { source: source.clone(), range: span };
        let place = ReferencePlaceId {
            source, function_span: span, declaration_span: span, block_span: span,
            binding: root.clone(), projections: Vec::new(),
            place: ScalarPlace::Name { name: "bytes".into(), span },
        };
        let candidate = InvalidationCandidate {
            origin: ReferenceOriginId(0), place: place.clone(),
            loan: ReferenceLoanId {
                mode: ScalarReferenceMutability::Mutable, origin_place: place,
                creation_span: span, parent: None,
            },
        };
        let mut roots = BTreeMap::from([
            (root.clone(), GroupedRootWindow::default()),
            (sibling.clone(), GroupedRootWindow::default()),
        ]);
        let mut opaque = None;
        let point = |id, kind| ReferenceFlowPoint {
            id: CfgPointId(id), kind, scope: ReferenceScopeId(0), source_span: address_span.clone(),
            successors: Default::default(), possible_origins: None,
        };
        let release = |candidates| CfgPointKind::Release { target: ReleaseTarget::Checked {
            address_point: CfgPointId(0), candidates, address_span: address_span.clone(),
        }};
        record_grouped_root_effect(&mut roots, &mut opaque, &point(8, release(vec![candidate])));
        assert!(roots[&root].admits(CfgPointId(7), opaque, true));
        assert!(!roots[&root].admits(CfgPointId(8), opaque, true));
        assert!(!roots[&root].admits(CfgPointId(7), opaque, false));
        assert!(roots[&sibling].admits(CfgPointId(8), opaque, true));
        roots.get_mut(&root).unwrap().read(CfgPointId(9));
        assert!(!roots[&root].admits(CfgPointId(7), opaque, true));
        record_grouped_root_effect(&mut roots, &mut opaque, &point(7, release(Vec::new())));
        assert!(!roots[&sibling].admits(CfgPointId(7), opaque, true));
        record_grouped_root_effect(&mut roots, &mut opaque, &point(5, CfgPointKind::Release {
            target: ReleaseTarget::Raw { binding: root },
        }));
        assert!(!roots[&sibling].admits(CfgPointId(5), opaque, true));
        assert!(roots[&sibling].admits(CfgPointId(4), opaque, true));
    }

    #[test]
    fn selected_return_components_require_external_primary_and_exact_internal_edges() {
        let key = |item| (0, item, None);
        let (a, b, c, base, sibling) = (key(0), key(1), key(2), key(3), key(4));
        let edge = |target, primary, recursive_allowed| SelectedReturnDependency { target, primary, recursive_allowed };
        let mut graph = vec![
            (a, vec![edge(b, true, true), edge(sibling, false, false)]),
            (b, vec![edge(c, true, true), edge(base, true, true)]),
            (c, vec![edge(a, true, true), edge(sibling, false, false)]),
        ];
        let accepted = selected_return_components(&graph);
        let [(members, dependencies)] = accepted.as_slice() else { panic!("expected one grounded component") };
        assert_eq!(members.iter().copied().collect::<BTreeSet<_>>(), BTreeSet::from([a, b, c]));
        assert_eq!(dependencies.len(), 2, "duplicate external target enters the wait list once");
        assert_eq!(dependencies.iter().copied().collect::<BTreeSet<_>>(), BTreeSet::from([base, sibling]));
        assert_eq!(accepted, selected_return_components(&graph), "dense traversal order is stable");

        graph[1].1.pop();
        assert!(selected_return_components(&graph).is_empty(), "a sibling is not a result ground");
        graph[1].1.push(edge(base, true, true));
        graph[2].1[0] = edge(a, false, false);
        assert!(selected_return_components(&graph).is_empty(), "sibling recursion cannot close a result cycle");
        graph[2].1[0] = edge(a, true, false);
        assert!(selected_return_components(&graph).is_empty(), "an unchecked primary edge cannot close a result cycle");
    }

    #[test]
    fn indirect_fresh_array_use_requires_the_same_normalized_signature() {
        let row = |element: ScalarType, count: usize, result: ScalarType, span: ByteSpan| CheckedCallSignature {
            parameters: std::iter::once(ScalarType::RuntimeArray { element: Box::new(element.clone()), span })
                .chain(std::iter::repeat_n(ScalarType::U64, count)).collect(),
            outputs: ScalarOutputSequence {
                outputs: vec![ScalarOutput { ty: ScalarType::RuntimeArray { element: Box::new(element), span }, span },
                    ScalarOutput { ty: result, span }],
                span,
            },
            overload: None,
            overload_origin: None,
        };
        let base = row(ScalarType::U8, 3, ScalarType::U64, ByteSpan::new(1, 4));
        let candidates = HashSet::from([fresh_recursive_call_signature(
            base.parameters.iter(), base.outputs.outputs.iter().map(|output| &output.ty),
        )]);
        let other_site = ByteSpan::new(5, 9);
        assert!(could_call_fresh_recursive_array(None, &candidates));
        assert!(could_call_fresh_recursive_array(Some(&row(ScalarType::U8, 3, ScalarType::U64, other_site)), &candidates));
        assert!(!could_call_fresh_recursive_array(Some(&row(ScalarType::U16, 3, ScalarType::U64, other_site)), &candidates));
        assert!(!could_call_fresh_recursive_array(Some(&row(ScalarType::U8, 2, ScalarType::U64, other_site)), &candidates));
        assert!(!could_call_fresh_recursive_array(Some(&row(ScalarType::U8, 3, ScalarType::Bool, other_site)), &candidates));
    }

    #[test]
    fn prepared_sibling_receipts_have_exact_bindings_and_unbounded_birth_order() {
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            for (count, wrong_use) in [(1, false), (2, false), (5, false), (5, true)] {
                let mut work = String::new();
                for i in 0..count {
                    let init = if i % 2 == 0 { format!("make({i})") }
                        else { format!("if (take) {{ make({i}) }} else {{ if (take) {{ make(11) }} else {{ make(12) }} }}") };
                    work.push_str(&format!("Parcel side{i} = {init};\n"));
                }
                for i in (0..count).rev() {
                    let use_expr = if wrong_use && i == count - 1 { format!("side{i}") }
                        else { format!("side{i}.stamp") };
                    work.push_str(&format!("{use_expr};\n"));
                }
                let forward = count == 5 && !wrong_use;
                let continuation = if forward {
                    "Parcel delivered = relay(selected);
                     u64 saved1 = read_amount(&delivered);
                     u64 saved2 = read_amount(&delivered);
                     u64 saved3 = read_amount(&delivered);
                     saved1 + (saved2 + saved3)"
                } else {
                    "selected.stamp"
                };
                let text = format!("%%start
struct Parcel {{ u64 stamp; }}
Parcel(u64) make = fn(stamp) {{ Parcel payload = {{ .stamp = stamp; }}; payload }};
Parcel(Parcel) relay = fn(incoming) {{ incoming }};
u64(*Parcel) read_amount = fn(view) {{ (*view).stamp }};
u64(bool) inspect = fn(take) {{
    Parcel selected = if (take) {{ make(7) }} else {{ make(9) }};
    {work}
    {continuation}
}};
%%end");
                let source = SourceIdentity::new("project".into(), "workbench".into(), "src/sibling_choice.w".into(), "r1".into());
                let parsed = crate::parse_source(source.clone(), text, &[]);
                assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
                let prepared = prepare_scalar_project(
                    vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
                    vec![source.clone()], ScalarPreparationInputs { target_layout },
                ).unwrap_or_else(|failure| panic!("{:?}", failure.diagnostics));
                let module = &prepared.project().modules[0];
                let item = module.items.iter().position(|decl|
                    matches!(decl, ScalarItem::Function(f) if f.name == "inspect")).expect("exact fixture");
                let sites = prepared.function_calls(0, item);
                let build = analyze_scalar_build(&prepared);
                assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
                let results = build.into_reference_results();
                let result = results.function_result(0, item, None).expect("inspected route");
                let body = Body { facts: Some(&result.aggregate), cfg: &result.cfg, sites, source: &source,
                    is_monomorphic: true, supports_input_result: false };
                let (relay_item, relay) = module.items.iter().enumerate().find_map(|(item, decl)| match decl {
                    ScalarItem::Function(f) if f.name == "relay" => Some((item, f)),
                    _ => None,
                }).expect("exact relay declaration");
                let relay_result = results.function_result(0, relay_item, None).expect("prepared relay");
                let relay_body = Body { facts: Some(&relay_result.aggregate), cfg: &relay_result.cfg,
                    sites: prepared.function_calls(0, relay_item), source: &source,
                    is_monomorphic: true, supports_input_result: false };
                let relay_slot = relay_body.exact_identity_relay_slot().expect("authentic identity relay");
                let choice = body.local_receipt_choice(|point| match &result.cfg.points.get(point.0)?.kind {
                    CfgPointKind::Call { target: ResolvedCallTarget::ModuleCallable {
                        source: actual, declaration_span, concrete: ConcreteCallSelection::Declaration,
                    }, .. } if *actual == source && *declaration_span == relay.name_span => Some(relay_slot),
                    _ => None,
                });
                assert_eq!(choice.is_some(), !wrong_use, "layout={target_layout:?}, siblings={count}");
                if let Some(choice) = choice {
                    assert_eq!(choice.sibling_calls.len(), (count + 1) / 2);
                    assert_eq!(choice.sibling_choices.len(), count / 2);
                    assert_eq!(choice.all_producers().copied().chain(choice.recommits.iter().map(|step| step.point))
                        .collect::<BTreeSet<_>>(), result.aggregate.calls.keys().copied().collect());
                    assert_eq!(choice.recommits.len(), usize::from(forward));
                    assert_eq!(result.aggregate.local_choice_reader_calls.len(), if forward { 3 } else { 0 });
                    assert!(choice.sibling_calls.windows(2).all(|pair| pair[0] < pair[1]));
                    assert!(choice.sibling_choices.windows(2).all(|pair| pair[0].join < pair[1].join));
                }
            }
        }
    }

    #[test]
    fn prepared_saved_observations_follow_exact_lexical_scalars_without_budgets() {
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            for (count, foreign) in [(1, false), (2, false), (3, false), (12, false), (12, true)] {
                let declarations = (0..count).map(|i| format!("u64 saved{i} = read_amount(&selected);"))
                    .collect::<Vec<_>>().join("\n");
                let mut summands = (0..count).map(|i| format!("saved{i}")).collect::<Vec<_>>();
                if foreign { summands.push("external".to_owned()); }
                // Balanced arithmetic varies the number of exact postfix
                // points without changing the depth of the source proof.
                fn sum(parts: &[String]) -> String {
                    if parts.len() == 1 { return parts[0].clone(); }
                    let (lhs, rhs) = parts.split_at(parts.len() / 2);
                    format!("({} + {})", sum(lhs), sum(rhs))
                }
                let extra_ty = if foreign { ", u64" } else { "" };
                let extra_name = if foreign { ", external" } else { "" };
                let text = format!("%%start
struct Parcel {{ u64 stamp; }}
Parcel(u64) make = fn(stamp) {{ Parcel parcel = {{ .stamp = stamp; }}; parcel }};
u64(*Parcel) read_amount = fn(view) {{ (*view).stamp }};
u64(bool{extra_ty}) inspect = fn(take{extra_name}) {{
    Parcel selected = if (take) {{ make(2) }} else {{ make(5) }};
    {declarations}
    {}
}};
%%end",sum(&summands));
                let source = SourceIdentity::new("project".into(), "workbench".into(), "src/saved_choice.w".into(), "r1".into());
                let parsed = crate::parse_source(source.clone(), text, &[]);
                assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
                let prepared = prepare_scalar_project(
                    vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
                    vec![source.clone()], ScalarPreparationInputs { target_layout },
                ).unwrap_or_else(|failure| panic!("{:?}", failure.diagnostics));
                let module = &prepared.project().modules[0];
                let item = module.items.iter().enumerate().find_map(|(item, decl)| match decl {
                    ScalarItem::Function(function) if function.name == "inspect" => Some(item),
                    _ => None,
                }).expect("exact named fixture");
                let sites = prepared.function_calls(0, item);
                let build = analyze_scalar_build(&prepared);
                assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
                let results = build.into_reference_results();
                let result = results.function_result(0, item, None).expect("inspected reference route");
                assert_eq!(result.aggregate.local_choice_reader_calls.len(), count);
                let body = Body { facts: Some(&result.aggregate), cfg: &result.cfg, sites, source: &source,
                    is_monomorphic: true, supports_input_result: false };
                let choice = body.local_receipt_choice(|_| None);
                assert_eq!(choice.is_some(), !foreign, "count={count}, layout={target_layout:?}");
                if let Some(choice) = choice {
                    assert_eq!(choice.leaves.len(), 2);
                    assert!(matches!(choice.use_site, LocalChoiceUse::Observe(_)));
                }
            }
        }
    }

    #[test]
    fn owning_call_preparation_uses_typed_arity_and_exact_forwarding_slots() {
        let text = "%%start
struct Parcel { u64 stamp; }
Parcel(u64, Parcel, u64, u64, u64, u64) identity = fn(a, owner, b, c, d, e) {
    a; b; c; d; e; owner
};
Parcel(Parcel, u64, u64, u64, u64, u64) forward = fn(owner, a, b, c, d, e) {
    identity(e, owner, d, c, b, a)
};
Parcel(Parcel, u64, u64, u64, u64, u64) changed = fn(owner, a, b, c, d, e) {
    identity(e + 1, owner, d, c, b, a)
};
u64(Parcel, Parcel, u64, Parcel, Parcel, Parcel) sink = fn(a, b, key, c, d, e) {
    a.stamp + b.stamp + c.stamp + d.stamp + e.stamp + key
};
u64(Parcel, Parcel, Parcel, u64, Parcel, Parcel) wide = fn(a, b, c, key, d, e) {
    sink(e, a, key, d, c, b)
};
u64(Parcel, Parcel, Parcel, u64, Parcel, Parcel) wide_changed = fn(a, b, c, key, d, e) {
    sink(e, a, key + 1, d, c, b)
};
%%end";
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let source = SourceIdentity::new("project".into(), "workbench".into(), "src/owning_arity.w".into(), "r1".into());
            let parsed = crate::parse_source(source.clone(), text.to_owned(), &[]);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let prepared = prepare_scalar_project(
                vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
                vec![source.clone()], ScalarPreparationInputs { target_layout },
            ).unwrap_or_else(|failure| panic!("{:?}", failure.diagnostics));
            let module = &prepared.project().modules[0];
            for (item, value) in module.items.iter().enumerate() {
                let ScalarItem::Function(function) = value else { continue };
                let sites = prepared.function_calls(0, item);
                let mut errors = Vec::new();
                let result = derive_function_reference_result(
                    &source, function, &HashSet::new(), sites, &module.structs, &module.enums,
                    None, ReferenceCapture { call_points: true, ..Default::default() }, &mut errors,
                );
                assert!(errors.is_empty(), "{errors:?}");
                let body = Body { facts: Some(&result.aggregate), cfg: &result.cfg, sites, source: &source,
                    is_monomorphic: true, supports_input_result: false };
                match function.name.as_str() {
                    "identity" => assert_eq!(body.exact_identity_relay_slot(), Some(1)),
                    "forward" => {
                        let (source, call, destination) = body.exact_identity_relay_dependency().expect("wide exact relay");
                        assert_eq!((source, destination), (0, 1));
                        assert!(matches!(&result.cfg.points[call.0].kind,
                            CfgPointKind::Call { argument_points, .. } if argument_points.len() == 6));
                    }
                    "changed" => assert!(body.exact_identity_relay_dependency().is_none()),
                    "wide" => {
                        let destinations: BTreeMap<_, _> = result.aggregate.multi_formal_forward.iter()
                            .map(|(&(_, _, destination), &source)| (destination, source)).collect();
                        assert_eq!(destinations, BTreeMap::from([(0, 5), (1, 0), (3, 4), (4, 2), (5, 1)]));
                    }
                    "wide_changed" => assert!(result.aggregate.multi_formal_forward.is_empty()),
                    _ => {}
                }
            }
        }
    }

    #[test]
    fn local_choice_source_covers_every_exact_prepared_leaf_without_a_numeric_cap() {
        fn choice_source(start: usize, end: usize, foreign: Option<usize>) -> String {
            if start + 1 == end {
                return if foreign == Some(start) { "control".to_owned() }
                    else { format!("make({start})") };
            }
            // Vary the number of leaves without making fixture depth itself
            // the stressor. Every branch and leaf still has its own CFG row.
            let midpoint = (start + end) / 2;
            format!("if (key < {midpoint}) {{ {} }} else {{ {} }}",
                choice_source(start, midpoint, foreign), choice_source(midpoint, end, foreign))
        }
        const SIZES: [(usize, bool); 5] = [(2, false), (8, false), (9, false), (33, false), (9, true)];
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            for (leaf_count, unowned_leaf) in SIZES {
                for returns in [false, true] {
                    let choice = choice_source(0, leaf_count, unowned_leaf.then_some(leaf_count - 1));
                    let extra_parameter = if unowned_leaf { ", Parcel" } else { "" };
                    let extra_binding = if unowned_leaf { ", control" } else { "" };
                    let output = if returns { "Parcel" } else { "u64" };
                    let use_choice = if returns { "Parcel forwarded = relay(selected); forwarded" }
                        else { "selected.stamp" };
                    let text = format!("%%start
struct Parcel {{ u64 stamp; }}
Parcel(u64) make = fn(stamp) {{
    Parcel parcel = {{ .stamp = stamp; }};
    parcel
}};
Parcel(Parcel) relay = fn(input) {{ input }};
{output}(u64{extra_parameter}) inspect = fn(key{extra_binding}) {{
    Parcel selected = {choice};
    {use_choice}
}};
%%end");
                    let source = SourceIdentity::new("project".into(), "workbench".into(), "src/local_choice.w".into(), "r1".into());
                    let parsed = crate::parse_source(source.clone(), text, &[]);
                    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
                    let prepared = prepare_scalar_project(
                        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
                        vec![source.clone()], ScalarPreparationInputs { target_layout },
                    ).unwrap_or_else(|failure| panic!("{:?}", failure.diagnostics));
                    let module = &prepared.project().modules[0];
                    let analyze = |name| {
                        let (item, function) = module.items.iter().enumerate().find_map(|(item, value)| {
                            match value {
                                ScalarItem::Function(function) if function.name == name => Some((item, function)),
                                _ => None,
                            }
                        }).expect("exact named fixture function");
                        let sites = prepared.function_calls(0, item);
                        let mut errors = Vec::new();
                        let result = derive_function_reference_result(
                            &source, function, &HashSet::new(), sites, &module.structs, &module.enums,
                            None, ReferenceCapture { call_points: true, ..Default::default() }, &mut errors,
                        );
                        assert!(errors.is_empty(), "{errors:?}");
                        (function, sites, result)
                    };
                    let (relay, relay_sites, relay_result) = analyze("relay");
                    let relay_body = Body { facts: Some(&relay_result.aggregate), cfg: &relay_result.cfg,
                        sites: relay_sites, source: &source, is_monomorphic: true, supports_input_result: false };
                    let slot = relay_body.exact_identity_relay_slot().expect("exact identity relay");
                    let (_, sites, mut result) = analyze("inspect");
                    let resolved_relay = |point: CfgPointId| match &result.cfg.points.get(point.0)?.kind {
                        CfgPointKind::Call { target: ResolvedCallTarget::ModuleCallable {
                            source: actual, declaration_span, concrete: ConcreteCallSelection::Declaration,
                        }, .. } if *actual == source && *declaration_span == relay.name_span => Some(slot),
                        _ => None,
                    };
                    let body = Body { facts: Some(&result.aggregate), cfg: &result.cfg, sites, source: &source,
                        is_monomorphic: true, supports_input_result: false };
                    let choice = body.local_receipt_choice(resolved_relay);
                    assert_eq!(choice.is_some(), !unowned_leaf,
                        "layout={target_layout:?}, leaves={leaf_count}, returns={returns}");
                    if let Some(choice) = choice {
                        assert_eq!(choice.leaves.len(), leaf_count);
                        assert_eq!(choice.leaves, result.aggregate.calls.keys().copied()
                            .filter(|&point| resolved_relay(point).is_none()).collect());
                        assert_eq!(choice.recommits.len(), usize::from(returns));
                        assert_eq!(matches!(choice.use_site, LocalChoiceUse::Return { .. }), returns);
                        assert_eq!(matches!(choice.use_site, LocalChoiceUse::Observe(_)), !returns);
                        let [first, second, ..] = choice.leaves.iter().copied().collect::<Vec<_>>()[..] else { unreachable!() };
                        let duplicate = result.aggregate.calls[&first];
                        result.aggregate.calls.insert(second, duplicate);
                        let ambiguous = Body { facts: Some(&result.aggregate), cfg: &result.cfg, sites, source: &source,
                            is_monomorphic: true, supports_input_result: false };
                        let root_type = &sites.structure.checked_types.expressions[&choice.conditional];
                        assert!(ambiguous.local_choice_leaves(choice.conditional, root_type, None, &LocalChoiceOccurrences::from_facts(&result.aggregate)).is_none(),
                            "same typed call occurrence at two points cannot be credited");
                    }
                }
            }
        }
    }

    #[test]
    fn recursive_array_replacement_closes_typed_owner_receipts() {
        for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            check_recursive_array_replacement_receipts(target);
        }
    }

    fn check_recursive_array_replacement_receipts(target_layout: ScalarTargetLayout) {
        let text = include_str!("../../../tests/fixtures/recursive-replacement.w");
        let source = SourceIdentity::new("project".into(), "workbench".into(), "src/recursive_replacement.w".into(), "r1".into());
        let parsed = crate::parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|failure| panic!("{:?}", failure.diagnostics));
        let module = &prepared.project().modules[0];
        let mut results = BTreeMap::new();
        let mut declarations = HashMap::new();
        let mut lookup = HashMap::new();
        for (item, declaration) in module.items.iter().enumerate() {
            let ScalarItem::Function(function) = declaration else { continue };
            let key = (0, item, None);
            let sites = prepared.function_calls(0, item);
            let mut errors = Vec::new();
            let result = derive_function_reference_result(&source, function, &HashSet::new(), sites,
                &module.structs, &module.enums, None, ReferenceCapture { call_points: true, ..Default::default() }, &mut errors);
            assert!(errors.is_empty(), "{errors:?}");
            results.insert(key, (result, sites));
            lookup.insert(function.name.as_str(), key);
            declarations.insert((&source, function.name_span), (0, item));
        }
        let mut bodies = BTreeMap::new();
        for (&key, (result, sites)) in &results {
            bodies.insert(key, Body { facts: Some(&result.aggregate), cfg: &result.cfg, sites, source: &source,
                is_monomorphic: true, supports_input_result: false });
        }
        let leaf = &results[&lookup["replace_owner"]].0;
        assert_eq!(leaf.aggregate.fresh_recommit_leaf, Some(RecommittedArrayExtent::Formal(1)),
            "fresh leaf declined: {:?}", leaf.cfg.initial_points);
        let key = lookup["recursive_return"];
        let recursive = &results[&key].0;
        let facts = &recursive.aggregate;
        assert!(facts.array_neutral && !facts.array_invalid && !facts.array_conditional_forwarded,
            "recursive effects declined: neutral={}, invalid={}, conditional={}; points={:?}",
            facts.array_neutral, facts.array_invalid, facts.array_conditional_forwarded, recursive.cfg.initial_points);
        assert_eq!(facts.array_returns.len(), 2, "return paths: {:?}", facts.array_returns);
        assert_eq!(facts.array_rebinds.len(), 2, "recommits: {:?}", facts.array_rebinds);
        assert_eq!(facts.array_calls.len(), 2, "calls: {:?}", facts.array_calls);
        let mut calls = facts.array_calls.iter().map(|(&point, (occurrence, _, _))| (point, *occurrence));
        let (first, first_occurrence) = calls.next().expect("first typed producer");
        let (second, second_occurrence) = calls.next().expect("second typed producer");
        let body = &bodies[&key];
        for (point, actual, foreign) in [(first, first_occurrence, second_occurrence),
            (second, second_occurrence, first_occurrence)] {
            let extent_slot = if target_body(&declarations, body.cfg, point) == Some(key) { 2 } else { 1 };
            assert!(recommit_extent_occurrence(body, point, actual, extent_slot).is_some());
            assert!(recommit_extent_occurrence(body, point, foreign, extent_slot).is_none(),
                "a peer call's equally typed extent must not be substituted");
        }
        assert_eq!(fresh_recursive_recommit(&bodies[&key], key, &bodies, &declarations),
            Some(RecommittedArrayExtent::Formal(2)), "recursive result declined: {:?}", facts.array_returns);
        let caller = &results[&lookup["recursive_replacement"]].0;
        assert_eq!(caller.aggregate.array_rebinds.len(), 1, "outer recommit declined: {:?}", caller.cfg.initial_points);
        assert_eq!(caller.aggregate.allocation_slots.len(), 1, "outer allocation: {:?}", caller.aggregate.allocation_slots);

        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let reservations = AggregateReservations {
            generic_runtime_writers: Default::default(),
            bodies: lookup.values().copied().map(|key| (key, true)).collect(),
            modules: vec![0],
            snapshot_struct: None,
            checked_access: false,
            target_layout: None,
        };
        let plans = build.aggregate(&reservations).expect("actual build ownership plans");
        let forwards = &plans.bodies[&key].fresh_array_recommits;
        assert_eq!(forwards.len(), 2);
        assert!(forwards.values().all(|receipt| receipt.forward));
        let receivers = &plans.bodies[&lookup["recursive_replacement"]].fresh_array_recommits;
        assert_eq!(receivers.len(), 1);
        assert!(receivers.values().all(|receipt| !receipt.forward));
    }

    fn synthetic_literal_array_pair() -> LiteralArrayPair {
        let allocation = |bind, length, elements| LiteralArrayBind {
            bind: CfgPointId(bind),
            placeholder: CfgPointId(bind - 1),
            position: BlockPosition { block: BlockOrdinal(0), item: 0 },
            length_occurrence: OccurrenceOrdinal(length),
            extent: FreshArrayExtent::Literal(elements),
        };
        LiteralArrayPair {
            caller: (0, 0, None),
            callee: (0, 1, None),
            established_alternate: None,
            original: allocation(2, 1, 3),
            fresh: allocation(3, 2, 11),
            final_output: OccurrenceOrdinal(3),
            write: LiteralArrayWrite {
                rhs: CfgPointId(3),
                writer: CfgPointId(4),
                producer: OccurrenceOrdinal(2),
                destination: OccurrenceOrdinal(3),
                argument: None,
            },
            exit: CfgPointId(5),
            block: BlockOrdinal(0),
            unit: None,
        }
    }

    #[test]
    fn literal_array_finalizer_selects_only_proved_monomorphic_callers() {
        let pair = synthetic_literal_array_pair();
        let mut facts = AggregateFlowResult { returning_leaf: true, ..AggregateFlowResult::default() };
        assert!(facts.has_observations());
        assert!(facts.proved_literal_array_caller(pair.caller, true).is_none());

        facts.literal_array_route = Some(LiteralArrayRoute::FreshLeaf {
            allocation: pair.fresh, output: pair.final_output,
        });
        assert!(facts.proved_literal_array_caller(pair.callee, true).is_none());

        facts.literal_array_route = Some(LiteralArrayRoute::Replacement {
            original: pair.original, write: pair.write, exit: pair.exit, block: pair.block, unit: None,
        });
        let route = facts.proved_literal_array_caller(pair.caller, true).expect("proved caller");
        assert!(std::ptr::eq(route, facts.literal_array_route.as_ref().unwrap()));
        assert!(facts.proved_literal_array_caller(pair.caller, false).is_none());
        assert!(facts.proved_literal_array_caller((pair.caller.0, pair.caller.1, Some(0)), true).is_none());
        facts.literal_array_unknown = true;
        assert!(facts.proved_literal_array_caller(pair.caller, true).is_none());
    }

    #[test]
    fn aggregate_observation_ignores_incomplete_literal_candidates() {
        let pair = synthetic_literal_array_pair();
        let span = ByteSpan::new(0, 0);
        let binding = ReferenceBindingId {
            source: SourceIdentity::new("project".into(), "package".into(), "metadata".into(), "r1".into()),
            function_span: span, declaration_span: span, block_span: span, kind: ReferenceBindingKind::Declared,
        };
        let mut facts = AggregateFlowFacts {
            allocations: BTreeMap::from([(binding, pair.original.bind)]),
            literal_array_bind: Some(pair.original),
            ..AggregateFlowFacts::default()
        };
        assert_eq!(facts.observation_mode(), None);
        facts.calls.insert(pair.write.rhs, pair.write.producer);
        assert_eq!(facts.observation_mode(), Some(AggregateObservationMode { literal: false, legacy: true }));
        facts.literal_array_write = Some(pair.write);
        facts.literal_array_writer = Some(BlockOrdinal(1));
        assert_eq!(facts.observation_mode(), Some(AggregateObservationMode { literal: false, legacy: true }));
        facts.literal_array_writer = None;
        assert_eq!(facts.observation_mode(), Some(AggregateObservationMode { literal: true, legacy: true }));
        facts.calls.clear();
        assert_eq!(facts.observation_mode(), Some(AggregateObservationMode { literal: true, legacy: false }));
        facts.literal_array_write = None;
        facts.literal_array_value = Some((pair.write.rhs, pair.final_output));
        assert_eq!(facts.observation_mode(), Some(AggregateObservationMode { literal: true, legacy: false }));
    }

    #[test]
    fn returned_array_index_static_offset_respects_target_signed_domain_and_stride() {
        for (target, maximum) in [(ScalarTargetLayout::NATIVE64, i64::MAX as u64),
            (ScalarTargetLayout::WASM32, i32::MAX as u64)]
        {
            assert!(returned_array_index_fits_offset(maximum, &ScalarType::U8, target));
            assert!(!returned_array_index_fits_offset(maximum + 1, &ScalarType::U8, target));
            assert!(returned_array_index_fits_offset(maximum / 16, &ScalarType::U128, target));
            assert!(!returned_array_index_fits_offset(maximum / 16 + 1, &ScalarType::U128, target));
            assert!(!returned_array_index_fits_offset(u64::MAX, &ScalarType::U128, target));
        }
    }

    #[test]
    fn array_descriptor_activation_requires_every_qualified_use_to_match() {
        let pair = synthetic_literal_array_pair();
        for unsupported in [None, Some(Some((pair.caller, pair.write.producer.0 + 1))), Some(None)] {
            let mut plans = ClosedAggregates::default();
            enroll_literal_array_pair(&mut plans, pair, LiteralArrayParameters::default());
            let mut census = OrdinaryCohorts::default();
            census.transport_uses.insert(pair.callee, Some(Vec::new()));
            census.record_transport_use(pair.callee, Some((pair.caller, pair.write.producer.0)));
            if let Some(unsupported) = unsupported {
                census.record_transport_use(pair.callee, unsupported);
                // A later valid use cannot reverse refusal.
                census.record_transport_use(pair.callee, Some((pair.caller, pair.write.producer.0)));
            }
            census.seal_array_descriptors(&mut plans);
            assert_eq!(plans.bodies[&pair.callee].array_descriptor_return, unsupported.is_none());
            assert_eq!(plans.bodies[&pair.caller].array_descriptor_calls.contains(&pair.write.producer.0),
                unsupported.is_none());
        }
    }

    #[test]
    fn checked_literal_array_pair_enrolls_distinct_receipts_at_the_exact_exit() {
        let pair = synthetic_literal_array_pair();
        let mut plans = ClosedAggregates::default();
        enroll_literal_array_pair(&mut plans, pair, LiteralArrayParameters::default());
        assert_eq!(plans.bodies.len(), 2);
        assert_eq!(plans.bodies[&pair.callee].literal_array, Some(ClosedLiteralArray::FreshLeaf {
            receipt: OriginalArrayReceipt { origin: CfgPointId(3), allocation: (0, 0) },
            length_occurrence: 2,
            extent: FreshArrayExtent::Literal(11),
            output: 3,
        }));
        let caller = &plans.bodies[&pair.caller];
        assert_eq!(caller.literal_array, Some(ClosedLiteralArray::Replacement {
            original: OriginalArrayReceipt { origin: CfgPointId(2), allocation: (0, 0) },
            original_length_occurrence: 1,
            original_elements: 3,
            call: 2,
            destination: 3,
            exit: CfgPointId(5),
            block: 0,
            extent: ReplacementArrayExtent::Literal(11),
            unit: None,
        }));
        assert_eq!(caller.scope_exits, BTreeMap::from([(0, CfgPointId(5))]));
        assert!(caller.releases.is_empty());

        let mut self_pair = ClosedAggregates::default();
        enroll_literal_array_pair(&mut self_pair, LiteralArrayPair { callee: pair.caller, ..pair },
            LiteralArrayParameters::default());
        assert!(self_pair.bodies.is_empty());

        for occupied in [pair.caller, pair.callee] {
            let mut overlapping = ClosedAggregates::default();
            overlapping.bodies.entry(occupied).or_default().ordinary_result = true;
            enroll_literal_array_pair(&mut overlapping, pair, LiteralArrayParameters::default());
            assert_eq!(overlapping.bodies.len(), 1);
            assert!(overlapping.bodies[&occupied].ordinary_result);
            assert!(overlapping.bodies[&occupied].literal_array.is_none());
        }
    }

    #[test]
    fn literal_array_preflight_is_atomic_and_reuses_only_the_exact_leaf() {
        let pair = synthetic_literal_array_pair();
        let parameters = LiteralArrayParameters::default();
        let mut result = ClosedAggregates::default();
        let prepared = preflight_literal_array_pair(&result, pair, parameters).expect("valid pair");
        assert!(matches!(prepared.new_leaf, Some((key, ClosedLiteralArray::FreshLeaf {
            extent: FreshArrayExtent::Literal(11), ..
        })) if key == pair.callee));
        assert!(result.bodies.is_empty());
        enroll_literal_array_pair(&mut result, pair, parameters);

        let next = LiteralArrayPair { caller: (0, 2, None), ..pair };
        let leaf = result.bodies[&pair.callee].literal_array;
        let mut incompatible = next;
        incompatible.fresh.extent = FreshArrayExtent::Literal(12);
        assert!(preflight_literal_array_pair(&result, incompatible, parameters).is_none());
        enroll_literal_array_pair(&mut result, incompatible, parameters);
        assert_eq!(result.bodies.len(), 2);
        assert_eq!(result.bodies[&pair.callee].literal_array, leaf);
        assert_eq!(result.bodies[&pair.caller].scope_exits, BTreeMap::from([(pair.block.0, pair.exit)]));

        let prepared = preflight_literal_array_pair(&result, next, parameters).expect("same leaf");
        assert!(prepared.new_leaf.is_none());
        assert_eq!(result.bodies.len(), 2);
        enroll_literal_array_pair(&mut result, next, parameters);
        assert_eq!(result.bodies.len(), 3);
        assert_eq!(result.bodies[&next.caller].scope_exits, BTreeMap::from([(next.block.0, next.exit)]));
        assert_eq!(result.bodies[&pair.callee].literal_array, leaf);
    }

    #[test]
    fn distinct_literal_array_preflight_reuses_both_established_leaves() {
        let mut pair = synthetic_literal_array_pair();
        let parameters = LiteralArrayParameters::default();
        let alternate = (0, 2, None);
        let mut alternate_allocation = pair.fresh;
        alternate_allocation.bind = CfgPointId(4);
        alternate_allocation.extent = FreshArrayExtent::Literal(13);
        let alternate_output = OccurrenceOrdinal(12);
        pair.established_alternate = Some((alternate, alternate_allocation, alternate_output));
        pair.unit = Some(LiteralArrayUnit {
            expression: OccurrenceOrdinal(4), condition: CfgPointId(4), operands: None, branch: CfgPointId(5),
            writer_side: ArrayWriterSide::Then, writer_entry: CfgPointId(6), writer_exit: CfgPointId(9),
            writer_block: BlockOrdinal(1), writer_scope: ReferenceScopeId(1),
            retained: Some(LiteralArrayRetained {
                entry: CfgPointId(10), exit: CfgPointId(13), block: BlockOrdinal(2), scope: ReferenceScopeId(2),
            }),
            other_write: Some(LiteralArrayWrite {
                rhs: CfgPointId(11), writer: CfgPointId(12), producer: OccurrenceOrdinal(7),
                destination: OccurrenceOrdinal(8), argument: None,
            }),
            join: CfgPointId(14),
        });
        pair.write.rhs = CfgPointId(7);
        pair.write.writer = CfgPointId(8);
        pair.exit = CfgPointId(15);

        let mut result = ClosedAggregates::default();
        enroll_literal_array_pair(&mut result, pair, parameters);
        assert!(result.bodies.is_empty());
        let primary_seed = LiteralArrayPair { caller: (0, 3, None), established_alternate: None, unit: None, ..pair };
        enroll_literal_array_pair(&mut result, primary_seed, parameters);
        enroll_literal_array_pair(&mut result, pair, parameters);
        assert_eq!(result.bodies.len(), 2);
        assert!(!result.bodies.contains_key(&pair.caller) && !result.bodies.contains_key(&alternate));

        let mut alternate_seed = LiteralArrayPair {
            caller: (0, 4, None), callee: alternate, fresh: alternate_allocation, final_output: alternate_output,
            ..primary_seed
        };
        alternate_seed.fresh.extent = FreshArrayExtent::Literal(12);
        let incompatible = preflight_literal_array_pair(&result, alternate_seed, parameters).unwrap().new_leaf.unwrap().1;
        result.bodies.entry(alternate).or_default().literal_array = Some(incompatible);
        enroll_literal_array_pair(&mut result, pair, parameters);
        assert_eq!(result.bodies.len(), 3);
        assert!(!result.bodies.contains_key(&pair.caller));
        assert_eq!(result.bodies[&alternate].literal_array, Some(incompatible));

        result.bodies.remove(&alternate);
        alternate_seed.fresh = alternate_allocation;
        enroll_literal_array_pair(&mut result, alternate_seed, parameters);
        let primary_plan = result.bodies[&pair.callee].literal_array;
        let alternate_plan = result.bodies[&alternate].literal_array;
        let prepared = preflight_literal_array_pair(&result, pair, parameters).expect("both exact leaves");
        assert!(prepared.new_leaf.is_none());
        assert!(matches!(prepared.replacement, ClosedLiteralArray::Replacement {
            extent: ReplacementArrayExtent::Literal(11),
            unit: Some(ClosedLiteralArrayUnit {
                other_writer: Some(ClosedLiteralArrayWrite {
                    call: 7, destination: 8, extent: ReplacementArrayExtent::Literal(13),
                }),
                ..
            }),
            ..
        }));
        enroll_literal_array_pair(&mut result, pair, parameters);
        assert_eq!(result.bodies.len(), 5);
        assert_eq!(result.bodies[&pair.callee].literal_array, primary_plan);
        assert_eq!(result.bodies[&alternate].literal_array, alternate_plan);
        let caller = &result.bodies[&pair.caller];
        assert_eq!(caller.scope_exits, BTreeMap::from([(pair.block.0, pair.exit)]));
        assert!(caller.releases.is_empty() && caller.input_releases.is_empty());
    }

    #[test]
    fn checked_formal_extent_enrolls_only_the_exact_u64_argument() {
        let mut pair = synthetic_literal_array_pair();
        pair.fresh.extent = FreshArrayExtent::Formal;
        pair.write.argument = Some(LiteralArrayArgument { read: CfgPointId(3), occurrence: OccurrenceOrdinal(9) });
        pair.write.rhs = CfgPointId(4);
        pair.write.writer = CfgPointId(5);
        pair.write.destination = OccurrenceOrdinal(10);
        pair.exit = CfgPointId(6);
        let formal = |ty| ParameterSlot {
            ordinal: 0,
            name: String::new(),
            span: ByteSpan::new(0, 0),
            ty,
        };
        let u64_slot = [formal(ScalarType::U64)];
        let u32_slot = [formal(ScalarType::U32)];
        let exact = LiteralArrayParameters {
            caller: &u64_slot,
            callee: &u64_slot,
            signature: &[ScalarType::U64],
        };

        let mut plans = ClosedAggregates::default();
        enroll_literal_array_pair(&mut plans, pair, exact);
        assert_eq!(plans.bodies.len(), 2);
        assert!(matches!(plans.bodies[&pair.callee].literal_array,
            Some(ClosedLiteralArray::FreshLeaf {
                receipt: OriginalArrayReceipt { origin: CfgPointId(3), .. },
                extent: FreshArrayExtent::Formal, ..
            })));
        let caller = &plans.bodies[&pair.caller];
        assert!(matches!(caller.literal_array, Some(ClosedLiteralArray::Replacement {
            original: OriginalArrayReceipt { origin: CfgPointId(2), .. },
            original_elements: 3, destination: 10,
            extent: ReplacementArrayExtent::Argument { occurrence: 9 }, ..
        })));
        assert_eq!(caller.scope_exits, BTreeMap::from([(pair.block.0, pair.exit)]));
        assert!(caller.releases.is_empty() && caller.input_releases.is_empty());

        let mut conflicting = pair;
        conflicting.caller = (0, 2, None);
        conflicting.fresh.extent = FreshArrayExtent::Literal(11);
        enroll_literal_array_pair(&mut plans, conflicting, exact);
        assert_eq!(plans.bodies.len(), 2);
        assert!(!plans.bodies.contains_key(&conflicting.caller));
        assert!(matches!(plans.bodies[&pair.callee].literal_array,
            Some(ClosedLiteralArray::FreshLeaf { extent: FreshArrayExtent::Formal, .. })));

        for rejected in [
            LiteralArrayParameters { callee: &u32_slot, ..exact },
            LiteralArrayParameters { caller: &u32_slot, callee: &u32_slot, signature: &[ScalarType::U32] },
        ] {
            let mut plans = ClosedAggregates::default();
            enroll_literal_array_pair(&mut plans, pair, rejected);
            assert!(plans.bodies.is_empty());
        }

        let mut dual = pair;
        dual.write.rhs = CfgPointId(8);
        dual.write.writer = CfgPointId(9);
        dual.write.argument = Some(LiteralArrayArgument { read: CfgPointId(7), occurrence: OccurrenceOrdinal(9) });
        dual.exit = CfgPointId(18);
        let other = LiteralArrayWrite {
            rhs: CfgPointId(13), writer: CfgPointId(14),
            producer: OccurrenceOrdinal(11), destination: OccurrenceOrdinal(13),
            argument: Some(LiteralArrayArgument { read: CfgPointId(12), occurrence: OccurrenceOrdinal(12) }),
        };
        let unit = LiteralArrayUnit {
            expression: OccurrenceOrdinal(4), condition: CfgPointId(4), operands: None, branch: CfgPointId(5),
            writer_side: ArrayWriterSide::Then, writer_entry: CfgPointId(6), writer_exit: CfgPointId(10),
            writer_block: BlockOrdinal(1), writer_scope: ReferenceScopeId(1),
            retained: Some(LiteralArrayRetained {
                entry: CfgPointId(11), exit: CfgPointId(15), block: BlockOrdinal(2), scope: ReferenceScopeId(2),
            }),
            other_write: Some(other),
            join: CfgPointId(17),
        };
        dual.unit = Some(unit);
        let mut plans = ClosedAggregates::default();
        enroll_literal_array_pair(&mut plans, dual, exact);
        let caller = &plans.bodies[&dual.caller];
        assert!(matches!(caller.literal_array, Some(ClosedLiteralArray::Replacement {
            extent: ReplacementArrayExtent::Argument { occurrence: 9 },
            unit: Some(ClosedLiteralArrayUnit {
                other_writer: Some(ClosedLiteralArrayWrite {
                    call: 11, destination: 13, extent: ReplacementArrayExtent::Argument { occurrence: 12 },
                }), ..
            }), ..
        })));
        assert_eq!(caller.scope_exits, BTreeMap::from([(dual.block.0, dual.exit)]));
        assert!(caller.releases.is_empty() && caller.input_releases.is_empty());

        for argument in [None, dual.write.argument] {
            let mut plans = ClosedAggregates::default();
            let unit = LiteralArrayUnit {
                other_write: Some(LiteralArrayWrite { argument, ..other }), ..unit
            };
            enroll_literal_array_pair(&mut plans, LiteralArrayPair { unit: Some(unit), ..dual }, exact);
            assert!(plans.bodies.is_empty());
        }
    }

    #[test]
    fn prepared_array_unit_cfg_enrolls_one_owner_exit_for_both_paths() {
        let source = SourceIdentity::new("project".into(), "package".into(), "metadata".into(), "r1".into());
        let span = ByteSpan::new(0, 0);
        let binding = ReferenceBindingId {
            source: source.clone(), function_span: span, declaration_span: span,
            block_span: span, kind: ReferenceBindingKind::Declared,
        };
        let place = ReferencePlaceId {
            source: source.clone(), function_span: span, declaration_span: span, block_span: span,
            binding: binding.clone(), projections: Vec::new(),
            place: ScalarPlace::Name { name: String::new(), span },
        };
        let unit = LiteralArrayUnit {
            expression: OccurrenceOrdinal(4), condition: CfgPointId(4), operands: None, branch: CfgPointId(5),
            writer_side: ArrayWriterSide::Then, writer_entry: CfgPointId(6), writer_exit: CfgPointId(9), writer_block: BlockOrdinal(1),
            writer_scope: ReferenceScopeId(1), retained: None, other_write: None, join: CfgPointId(10),
        };
        let mut pair = synthetic_literal_array_pair();
        pair.original.placeholder = CfgPointId(2);
        pair.original.bind = CfgPointId(3);
        pair.write.rhs = CfgPointId(7);
        pair.write.writer = CfgPointId(8);
        pair.write.producer = OccurrenceOrdinal(5);
        pair.write.destination = OccurrenceOrdinal(6);
        pair.exit = CfgPointId(11);
        let mut facts = AggregateFlowFacts {
            allocations: BTreeMap::from([(binding.clone(), pair.original.bind)]),
            literal_array_bind: Some(pair.original),
            literal_array_write: Some(pair.write),
            literal_array_unit: Some(unit),
            scope_exits: BTreeMap::from([(pair.exit, pair.block)]),
            ..AggregateFlowFacts::default()
        };
        let boolean = || ScalarExpression::Boolean { value: false, span };
        let point = |id, scope, kind, successors: &[usize]| ReferenceFlowPoint {
            id: CfgPointId(id), kind, source_span: SourceSpan::new(source.clone(), span),
            scope: ReferenceScopeId(scope), possible_origins: None,
            successors: successors.iter().copied().map(CfgPointId).collect(),
        };
        // These are compiler nodes only; no parser or emitter participates.
        let points = [
            point(0, 0, CfgPointKind::Entry, &[1]),
            point(1, 0, CfgPointKind::ScopeEnter, &[2]),
            point(2, 0, CfgPointKind::Evaluate(boolean()), &[3]),
            point(3, 0, CfgPointKind::Bind { binding: binding.clone() }, &[4]),
            point(4, 0, CfgPointKind::Evaluate(boolean()), &[5]),
            point(5, 0, CfgPointKind::Branch { condition: boolean() }, &[6, 10]),
            point(6, 1, CfgPointKind::ScopeEnter, &[7]),
            point(7, 1, CfgPointKind::Call {
                expression: ScalarExpression::Call {
                    receiver: None, name: String::new(), receiver_span: None, name_span: span,
                    type_arguments: Vec::new(), arguments: Vec::new(), overload_selection: None, span,
                },
                output: 0, argument_points: Vec::new(),
                target: ResolvedCallTarget::ModuleCallable {
                    source: source.clone(), declaration_span: span, concrete: ConcreteCallSelection::Declaration,
                },
            }, &[8]),
            point(8, 1, CfgPointKind::Assign {
                target: place, rhs_point: pair.write.rhs,
                previous_origins: BTreeSet::new(), previous_loans: Vec::new(),
            }, &[9]),
            point(9, 1, CfgPointKind::ScopeExit, &[10]),
            point(10, 0, CfgPointKind::Join, &[11]),
            point(11, 0, CfgPointKind::ScopeExit, &[]),
        ];
        let observe = |facts: &AggregateFlowFacts, points: &[ReferenceFlowPoint], path: &[usize],
                       result: &mut AggregateFlowResult| {
            let mut state = AggregateEdgeState::default();
            for &id in path {
                facts.visit_literal_array(&points[id], &mut state, result);
            }
        };
        let writer = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
        let fallthrough = [0, 1, 2, 3, 4, 5, 10, 11];
        let mut observed = AggregateFlowResult::default();
        observe(&facts, &points, &writer, &mut observed);
        assert!(observed.proved_literal_array_route().is_none());
        observe(&facts, &points, &fallthrough, &mut observed);
        let Some(LiteralArrayRoute::Replacement { original, write, exit, block, unit: proved }) =
            observed.proved_literal_array_route() else { panic!("missing checked joined ownership") };
        assert_eq!((original, write, exit, block, proved),
            (pair.original, pair.write, pair.exit, pair.block, Some(unit)));

        let mut plans = ClosedAggregates::default();
        enroll_literal_array_pair(&mut plans, LiteralArrayPair { original, write, exit, block, unit: proved, ..pair },
            LiteralArrayParameters::default());
        let caller = &plans.bodies[&pair.caller];
        assert!(matches!(caller.literal_array, Some(ClosedLiteralArray::Replacement {
            unit: Some(ClosedLiteralArrayUnit { expression: 4, writer_block: 1, writer_side: ArrayWriterSide::Then, retained_block: None, other_writer: None }), ..
        })));
        assert_eq!(caller.scope_exits, BTreeMap::from([(0, CfgPointId(11))]));
        assert!(caller.releases.is_empty() && caller.input_releases.is_empty());

        // Exercise the same visitor with the two exact operand points.
        let mut formal = binding.clone();
        formal.declaration_span = ByteSpan::new(1, 2);
        let integer = ScalarExpression::Integer { value: 0.into(), span };
        let comparison = ScalarExpression::Binary {
            operator: BinaryOperator::Equal,
            left: Box::new(ScalarExpression::Name { name: String::new(), span }),
            right: Box::new(integer.clone()),
            span,
        };
        let mut compared = points.to_vec();
        compared[3].successors = vec![CfgPointId(12)];
        compared[4].kind = CfgPointKind::Evaluate(comparison.clone());
        compared[5].kind = CfgPointKind::Branch { condition: comparison };
        compared.push(point(12, 0, CfgPointKind::Read { binding: formal }, &[13]));
        compared.push(point(13, 0, CfgPointKind::Evaluate(integer), &[4]));
        facts.literal_array_unit = Some(LiteralArrayUnit {
            operands: Some([CfgPointId(12), CfgPointId(13)]),
            ..unit
        });
        let check_comparison = |points: &[ReferenceFlowPoint]| {
            let mut observed = AggregateFlowResult::default();
            observe(&facts, points, &[0, 1, 2, 3, 12, 13, 4, 5, 6, 7, 8, 9, 10, 11], &mut observed);
            observe(&facts, points, &[0, 1, 2, 3, 12, 13, 4, 5, 10, 11], &mut observed);
            observed.proved_literal_array_route().is_some()
        };
        assert!(check_comparison(&compared));
        let CfgPointKind::Evaluate(ScalarExpression::Binary { operator, .. }) = &mut compared[4].kind
        else { unreachable!() };
        *operator = BinaryOperator::Add;
        assert!(!check_comparison(&compared));
        facts.literal_array_unit = Some(unit);

        let mut different_binding = points.clone();
        let CfgPointKind::Assign { target, .. } = &mut different_binding[8].kind else { unreachable!() };
        target.binding.declaration_span = ByteSpan::new(1, 2);
        target.declaration_span = target.binding.declaration_span;

        let mut wrong_edges = points.clone();
        wrong_edges[5].successors.swap(0, 1);

        let mut unexpected_effect = points.clone();
        unexpected_effect[4].kind = CfgPointKind::Bind { binding: binding.clone() };

        let mut wrong_root_exit = points.clone();
        wrong_root_exit[11].kind = CfgPointKind::Join;

        for changed in [different_binding, wrong_edges, unexpected_effect, wrong_root_exit] {
            let mut observed = AggregateFlowResult::default();
            observe(&facts, &changed, &writer, &mut observed);
            observe(&facts, &changed, &fallthrough, &mut observed);
            assert!(observed.literal_array_unknown);
            assert!(observed.proved_literal_array_route().is_none());
        }

        // In the explicit two-arm form, preserving the original requires
        // the exact no-effect scope edge, not a shortcut from the branch.
        let mut explicit = points.to_vec();
        explicit[9].successors = vec![CfgPointId(12)];
        explicit[10] = point(10, 2, CfgPointKind::ScopeEnter, &[11]);
        explicit[11] = point(11, 2, CfgPointKind::ScopeExit, &[12]);
        explicit.push(point(12, 0, CfgPointKind::Join, &[13]));
        explicit.push(point(13, 0, CfgPointKind::ScopeExit, &[]));
        facts.literal_array_unit = Some(LiteralArrayUnit {
            retained: Some(LiteralArrayRetained {
                entry: CfgPointId(10), exit: CfgPointId(11),
                block: BlockOrdinal(2), scope: ReferenceScopeId(2),
            }),
            join: CfgPointId(12),
            ..unit
        });
        facts.scope_exits = BTreeMap::from([(CfgPointId(13), pair.block)]);
        let writer = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13];
        let retained = [0, 1, 2, 3, 4, 5, 10, 11, 12, 13];
        let mut observed = AggregateFlowResult::default();
        observe(&facts, &explicit, &writer, &mut observed);
        assert!(observed.proved_literal_array_route().is_none());
        observe(&facts, &explicit, &retained, &mut observed);
        let Some(LiteralArrayRoute::Replacement { original, write, exit, block, unit }) =
            observed.proved_literal_array_route() else { panic!("missing explicit retained edge proof") };
        assert_eq!((exit, unit), (CfgPointId(13), facts.literal_array_unit));

        let mut plans = ClosedAggregates::default();
        enroll_literal_array_pair(&mut plans, LiteralArrayPair { original, write, exit, block, unit, ..pair },
            LiteralArrayParameters::default());
        let caller = &plans.bodies[&pair.caller];
        assert!(matches!(caller.literal_array, Some(ClosedLiteralArray::Replacement {
            unit: Some(ClosedLiteralArrayUnit { retained_block: Some(2), .. }), ..
        })));
        assert_eq!(caller.scope_exits, BTreeMap::from([(0, CfgPointId(13))]));
        assert!(caller.releases.is_empty() && caller.input_releases.is_empty());

        explicit[11].kind = CfgPointKind::Read { binding };
        let mut observed = AggregateFlowResult::default();
        observe(&facts, &explicit, &writer, &mut observed);
        observe(&facts, &explicit, &retained, &mut observed);
        assert!(observed.literal_array_unknown);
        assert!(observed.proved_literal_array_route().is_none());

        // Mirror the compiler's then-before-else construction order.
        let call = explicit[7].kind.clone();
        let mut assign = explicit[8].kind.clone();
        let CfgPointKind::Assign { rhs_point, .. } = &mut assign else { unreachable!() };
        *rhs_point = CfgPointId(9);
        explicit[5].successors = vec![CfgPointId(6), CfgPointId(8)];
        explicit[6] = point(6, 1, CfgPointKind::ScopeEnter, &[7]);
        explicit[7] = point(7, 1, CfgPointKind::ScopeExit, &[12]);
        explicit[8] = point(8, 2, CfgPointKind::ScopeEnter, &[9]);
        explicit[9] = point(9, 2, call, &[10]);
        explicit[10] = point(10, 2, assign, &[11]);
        explicit[11] = point(11, 2, CfgPointKind::ScopeExit, &[12]);
        facts.literal_array_write = Some(LiteralArrayWrite {
            rhs: CfgPointId(9), writer: CfgPointId(10), ..pair.write
        });
        let mirrored = LiteralArrayUnit {
            writer_side: ArrayWriterSide::Else,
            writer_entry: CfgPointId(8), writer_exit: CfgPointId(11),
            writer_block: BlockOrdinal(2), writer_scope: ReferenceScopeId(2),
            retained: Some(LiteralArrayRetained {
                entry: CfgPointId(6), exit: CfgPointId(7), block: BlockOrdinal(1), scope: ReferenceScopeId(1),
            }),
            join: CfgPointId(12),
            ..unit.expect("observed explicit conditional")
        };
        facts.literal_array_unit = Some(mirrored);
        let retained_then = [0, 1, 2, 3, 4, 5, 6, 7, 12, 13];
        let writer_else = [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13];
        let mut observed = AggregateFlowResult::default();
        observe(&facts, &explicit, &retained_then, &mut observed);
        assert!(observed.proved_literal_array_route().is_none());
        observe(&facts, &explicit, &writer_else, &mut observed);
        let Some(LiteralArrayRoute::Replacement { original, write, exit, block, unit }) =
            observed.proved_literal_array_route() else { panic!("missing mirrored ownership proof") };
        assert_eq!(unit, Some(mirrored));
        let mut plans = ClosedAggregates::default();
        enroll_literal_array_pair(&mut plans, LiteralArrayPair { original, write, exit, block, unit, ..pair },
            LiteralArrayParameters::default());
        let caller = &plans.bodies[&pair.caller];
        assert!(matches!(caller.literal_array, Some(ClosedLiteralArray::Replacement {
            unit: Some(ClosedLiteralArrayUnit {
                writer_side: ArrayWriterSide::Else, writer_block: 2, retained_block: Some(1), ..
            }), ..
        })));
        assert_eq!(caller.scope_exits, BTreeMap::from([(0, CfgPointId(13))]));
        assert!(caller.releases.is_empty() && caller.input_releases.is_empty());

        for (id, other_scope) in [
            (4, ReferenceScopeId(1)),
            (5, ReferenceScopeId(2)),
            (11, ReferenceScopeId(0)),
        ] {
            let mut wrong_scope = explicit.clone();
            wrong_scope[id].scope = other_scope;
            let mut observed = AggregateFlowResult::default();
            observe(&facts, &wrong_scope, &retained_then, &mut observed);
            observe(&facts, &wrong_scope, &writer_else, &mut observed);
            assert!(observed.literal_array_unknown);
            assert!(observed.proved_literal_array_route().is_none());
        }

        facts.literal_array_unit = Some(LiteralArrayUnit { writer_side: ArrayWriterSide::Then, ..mirrored });
        let mut observed = AggregateFlowResult::default();
        observe(&facts, &explicit, &retained_then, &mut observed);
        observe(&facts, &explicit, &writer_else, &mut observed);
        assert!(observed.literal_array_unknown);
        assert!(observed.proved_literal_array_route().is_none());

        let mut dual = points[..6].to_vec();
        dual[5].successors = vec![CfgPointId(6), CfgPointId(10)];
        let mut alternate_assign = points[8].kind.clone();
        let CfgPointKind::Assign { rhs_point, .. } = &mut alternate_assign else { unreachable!() };
        *rhs_point = CfgPointId(11);
        dual.extend([
            point(6, 1, CfgPointKind::ScopeEnter, &[7]),
            point(7, 1, points[7].kind.clone(), &[8]),
            point(8, 1, points[8].kind.clone(), &[9]),
            point(9, 1, CfgPointKind::ScopeExit, &[14]),
            point(10, 2, CfgPointKind::ScopeEnter, &[11]),
            point(11, 2, points[7].kind.clone(), &[12]),
            point(12, 2, alternate_assign, &[13]),
            point(13, 2, CfgPointKind::ScopeExit, &[14]),
            point(14, 0, CfgPointKind::Join, &[15]),
            point(15, 0, CfgPointKind::ScopeExit, &[]),
        ]);
        let other = LiteralArrayWrite {
            rhs: CfgPointId(11), writer: CfgPointId(12),
            producer: OccurrenceOrdinal(7), destination: OccurrenceOrdinal(8), argument: None,
        };
        let dual_unit = LiteralArrayUnit {
            retained: Some(LiteralArrayRetained {
                entry: CfgPointId(10), exit: CfgPointId(13),
                block: BlockOrdinal(2), scope: ReferenceScopeId(2),
            }),
            other_write: Some(other),
            join: CfgPointId(14),
            writer_side: ArrayWriterSide::Then,
            writer_entry: CfgPointId(6), writer_exit: CfgPointId(9),
            writer_block: BlockOrdinal(1), writer_scope: ReferenceScopeId(1),
            ..mirrored
        };
        facts.literal_array_write = Some(pair.write);
        facts.literal_array_unit = Some(dual_unit);
        facts.scope_exits = BTreeMap::from([(CfgPointId(15), pair.block)]);
        let writer_then = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15];
        let writer_else = [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15];
        let mut observed = AggregateFlowResult::default();
        observe(&facts, &dual, &writer_then, &mut observed);
        assert!(observed.proved_literal_array_route().is_none());
        observe(&facts, &dual, &writer_else, &mut observed);
        let Some(LiteralArrayRoute::Replacement { original, write, exit, block, unit }) =
            observed.proved_literal_array_route() else { panic!("missing two writer proof") };
        let mut plans = ClosedAggregates::default();
        enroll_literal_array_pair(&mut plans, LiteralArrayPair { original, write, exit, block, unit, ..pair },
            LiteralArrayParameters::default());
        let caller = &plans.bodies[&pair.caller];
        assert!(matches!(caller.literal_array, Some(ClosedLiteralArray::Replacement {
            unit: Some(ClosedLiteralArrayUnit { other_writer: Some(ClosedLiteralArrayWrite { call: 7, destination: 8, .. }), .. }), ..
        })));
        assert_eq!(caller.scope_exits, BTreeMap::from([(0, CfgPointId(15))]));
        assert!(caller.releases.is_empty() && caller.input_releases.is_empty());

        let mut crossed = dual.clone();
        crossed[7].successors = vec![CfgPointId(12)];
        let crossed_then = [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15];
        let mut observed = AggregateFlowResult::default();
        observe(&facts, &crossed, &crossed_then, &mut observed);
        observe(&facts, &crossed, &writer_else, &mut observed);
        assert!(observed.literal_array_unknown);
        assert!(observed.proved_literal_array_route().is_none());

        facts.literal_array_unit = Some(LiteralArrayUnit {
            other_write: Some(LiteralArrayWrite { writer: CfgPointId(8), ..other }), ..dual_unit
        });
        let mut observed = AggregateFlowResult::default();
        observe(&facts, &dual, &writer_then, &mut observed);
        observe(&facts, &dual, &writer_else, &mut observed);
        assert!(observed.literal_array_unknown);
        assert!(observed.proved_literal_array_route().is_none());
    }

    #[test]
    fn checked_array_join_requires_both_exact_owner_edges() {
        use LiteralArrayPhase::*;
        let unit = LiteralArrayUnit {
            expression: OccurrenceOrdinal(4),
            condition: CfgPointId(3),
            operands: None,
            branch: CfgPointId(4),
            writer_side: ArrayWriterSide::Then,
            writer_entry: CfgPointId(5),
            writer_exit: CfgPointId(8),
            writer_block: BlockOrdinal(1),
            writer_scope: ReferenceScopeId(1),
            retained: None,
            other_write: None,
            join: CfgPointId(9),
        };
        let mut observed = LiteralArrayJoin::default();
        let preserved = unit.arrive_at_join(unit.join, Forked(unit.branch));
        assert!(preserved == JoinedOriginal);
        observed.observe_exit(preserved);
        assert!(!observed.complete(false));

        for other in [
            unit.arrive_at_join(unit.join, WriterExit(unit.branch)),
            unit.arrive_at_join(unit.join, Forked(unit.writer_exit)),
            unit.arrive_at_join(unit.writer_exit, WriterExit(unit.writer_exit)),
            unit.arrive_at_join(unit.join, Replaced),
        ] {
            assert!(other == Unknown);
            observed.observe_exit(other);
            assert!(!observed.complete(false));
        }

        let replaced = unit.arrive_at_join(unit.join, WriterExit(unit.writer_exit));
        assert!(replaced == JoinedFresh);
        observed.observe_exit(replaced);
        assert!(observed.complete(false));
    }

    #[test]
    fn recursive_array_tail_needs_a_grounded_formal_path() {
        let body = (0, 1, None);
        let call = CfgPointId(5);
        let tail = || Some(ArrayReturnPath {
            dependencies: BTreeSet::from([call]),
            tail_call: Some(call),
            last_producer: Some(call),
        });
        let base = || Some(ArrayReturnPath {
            dependencies: BTreeSet::new(),
            tail_call: None,
            last_producer: None,
        });
        let resolve_self = |point| (point == call).then_some(body);

        assert_eq!(
            grounded_array_return_dependencies(body, &BTreeSet::from([base(), tail()]), resolve_self),
            Some(BTreeSet::from([body])),
        );
        assert_eq!(
            grounded_array_return_dependencies(body, &BTreeSet::from([tail()]), resolve_self),
            None,
        );
        assert_eq!(
            grounded_array_return_dependencies(body, &BTreeSet::from([base(), tail(), None]), resolve_self),
            None,
        );
        assert_eq!(
            grounded_array_return_dependencies(body, &BTreeSet::from([base(), tail()]), |_| None),
            None,
        );
        let unlinked_tail = Some(ArrayReturnPath {
            dependencies: BTreeSet::new(),
            tail_call: Some(call),
            last_producer: Some(call),
        });
        assert_eq!(
            grounded_array_return_dependencies(body, &BTreeSet::from([base(), unlinked_tail]), resolve_self),
            None,
        );
    }

    #[test]
    fn passive_raw_reader_requires_a_grounded_read_and_an_independent_checked_output() {
        let text = "%%start
leaf = overload {
    *u8(*?u8, *u8) => fn(data, foreign) {
        u8 value = unsafe { core.load<u8>(data) };
        &value
    };
    *u32(*?u8, *u32) => fn(data, foreign) {
        unsafe { core.load<u8>(data); };
        foreign
    };
};
*u8(*?u8, *u8) relay = fn(data, foreign) { leaf(data, foreign) };
*u32(*?u8, *u32) borrowed_relay = fn(data, foreign) { leaf(data, foreign) };
*u8(*?u8) unknown = fn(data) { u8 value = 0; if (data == null) { value = 0; }; &value };
*u8(*?u8) consuming = fn(data) {
    u8 value = 0;
    unsafe { value = core.load<u8>(data); core.free(data); };
    &value
};
%%end";
        for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
            let source = SourceIdentity::new("project".into(), "package".into(), "main.w".into(), "r1".into());
            let parsed = crate::parse_source(source.clone(), text.into(), &[]);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let (typed, occurrences) = typecheck_scalar_program_with_occurrences(
                derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), layout,
            );
            assert!(typed.diagnostics.is_empty(), "{:?}", typed.diagnostics);
            let program = typed.program;
            let calls = resolve_program_call_sites_with_occurrences(&program, occurrences).unwrap();
            let (updates, errors) = derive_and_converge_program_references(&program, &calls);
            assert!(errors.is_empty(), "{errors:?}");
            let mut bodies = BTreeMap::new();
            let mut declarations = HashMap::new();
            for (item, result) in &updates {
                let ScalarItem::Function(function) = &program.items[*item] else { unreachable!() };
                declarations.insert((&program.source, function.name_span), (0, *item));
                for (arm, result) in std::iter::once((None, result)).chain(
                    result.arms.iter().enumerate().map(|(index, result)| (Some(index), result)),
                ) {
                    let Some(sites) = calls.function_body(*item, arm) else { continue };
                    bodies.insert((0, *item, arm), Body {
                        facts: Some(&result.aggregate),
                        cfg: &result.cfg,
                        sites,
                        source: &program.source,
                        is_monomorphic: true,
                        supports_input_result: true,
                    });
                }
            }
            let mut proven = BTreeSet::new();
            for (item, arm, expected_error) in [
                (0, Some(0), None),
                (0, Some(1), Some("unproved ordinary raw read formal")),
                (1, None, None),
                (2, None, Some("unproved ordinary raw read formal")),
                (3, None, Some("no proven load")),
                (4, None, Some("unproved ordinary raw read use")),
            ] {
                let result = prove_read_views(((0, item, arm), ReadSource::Formal(0)), &bodies, &declarations, &mut proven);
                match expected_error {
                    Some(expected) => assert!(result.unwrap_err().contains(expected)),
                    None => result.unwrap(),
                }
            }
        }
    }

    #[test]
    fn passive_carrier_consumes_a_whole_move_in_the_exact_selected_reader() {
        let text = "%%start
struct InputBuffer { *?u8 data; u64 length; }
struct OtherBuffer { *?u32 data; u64 length; }
struct AmbiguousBuffer { *?u8 data; *?u8 spare; }
*u8(InputBuffer) read = fn(input) {
    u8 out = 0;
    if (input.data != null) {
        unsafe { out = core.load<u8>(input.data); };
    };
    &out
};
*u32(OtherBuffer) consume = fn(input) {
    u32 out = 0;
    unsafe { out = core.load<u32>(input.data); core.free(input.data); };
    &out
};
*u8(AmbiguousBuffer) ambiguous = fn(input) {
    u8 out = 0;
    unsafe { out = core.load<u8>(input.data); };
    &out
};
pick = overload {
    *u8(InputBuffer) => fn(input) { read(input) };
    *u32(OtherBuffer) => fn(input) { consume(input) };
    *u8(AmbiguousBuffer) => fn(input) { ambiguous(input) };
};
%%end";
        for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
            let source = SourceIdentity::new("project".into(), "package".into(), "main.w".into(), "r1".into());
            let parsed = crate::parse_source(source.clone(), text.into(), &[]);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let (typed, occurrences) = typecheck_scalar_program_with_occurrences(
                derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), layout,
            );
            assert!(typed.diagnostics.is_empty(), "{:?}", typed.diagnostics);
            let program = typed.program;
            let calls = resolve_program_call_sites_with_occurrences(&program, occurrences).unwrap();
            let (updates, errors) = derive_and_converge_program_references(&program, &calls);
            assert!(errors.is_empty(), "{errors:?}");
            let mut bodies = BTreeMap::new();
            let mut declarations = HashMap::new();
            for (item, result) in &updates {
                let ScalarItem::Function(function) = &program.items[*item] else { unreachable!() };
                declarations.insert((&program.source, function.name_span), (0, *item));
                for (arm, result) in std::iter::once((None, result)).chain(
                    result.arms.iter().enumerate().map(|(index, result)| (Some(index), result)),
                ) {
                    let Some(sites) = calls.function_body(*item, arm) else { continue };
                    bodies.insert((0, *item, arm), Body {
                        facts: Some(&result.aggregate),
                        cfg: &result.cfg,
                        sites,
                        source: &program.source,
                        is_monomorphic: true,
                        supports_input_result: true,
                    });
                }
            }
            let selection = updates.last().unwrap().0;
            let mut proven = BTreeSet::new();
            assert_eq!(prove_read_views(((0, selection, Some(0)), ReadSource::Carrier(0)),
                &bodies, &declarations, &mut proven), Ok(()));
            assert!(prove_read_views(((0, selection, Some(1)), ReadSource::Carrier(0)),
                &bodies, &declarations, &mut proven).is_err());
            assert!(prove_read_views(((0, selection, Some(2)), ReadSource::Carrier(0)),
                &bodies, &declarations, &mut proven).unwrap_err().contains("unproved ordinary raw read formal"));
        }
    }

    #[test]
    fn checked_loan_of_received_aggregate_cannot_escape() {
        let text = r#"%%start
struct Reading { *?u8 data; u64 length; }
Reading(u64) make_reading = fn(length) {
    u8[length] backing;
    backing[0] = 19;
    *?u8 data = null;
    unsafe { data = &?backing[0]; };
    Reading packet = { .data = data; .length = length; };
    packet
};
*Reading(u64) expose = fn(length) {
    Reading packet = make_reading(length);
    *Reading view = &packet;
    view
};
%%end"#;
        let conditional = text.replace(
            "    view\n",
            "    *Reading alias = if (length == 0) { null } else { view };\n    alias\n",
        );
        assert_ne!(text, conditional);
        for text in [text, conditional.as_str()] {
            for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
                let source = SourceIdentity::new("project".into(), "package".into(), "main.w".into(), "r1".into());
                let parsed = crate::parse_source(source.clone(), text.into(), &[]);
                assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
                let prepared = crate::prepare_scalar_project(
                    vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
                    vec![source],
                    crate::ScalarPreparationInputs { target_layout },
                )
                .unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
                let build = crate::analyze_scalar_build(&prepared);
                assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
                let module = &prepared.project().modules[0];
                let reservations = AggregateReservations {
                    generic_runtime_writers: Default::default(),
                    bodies: module.items.iter().enumerate().filter_map(|(item, declaration)| {
                        matches!(declaration, ScalarItem::Function(_)).then_some(((0, item, None), true))
                    }).collect(),
                    modules: vec![0],
                    snapshot_struct: None,
                    checked_access: false,
                    target_layout: None,
                };
                let error = build.aggregate(&reservations).err().expect("escaped receipt loan");
                assert!(error.contains("aggregate owning receipt has an unproved checked loan"), "{error}");
            }
        }
    }

    #[test]
    fn scope_receipts_reject_disagreement_between_paths() {
        let span = ByteSpan::new(0, 8);
        let left = ReferenceBindingId {
            source: SourceIdentity::new("project".into(), "package".into(), "main.w".into(), "r1".into()),
            function_span: span,
            declaration_span: ByteSpan::new(1, 2),
            block_span: span,
            kind: ReferenceBindingKind::Declared,
        };
        let right = ReferenceBindingId { declaration_span: ByteSpan::new(3, 4), ..left.clone() };
        let a = OwnerSource::Call(CfgPointId(1));
        let b = OwnerSource::Call(CfgPointId(2));
        let mut exit = ScopeEndpoint::default();
        exit.observe(BTreeSet::from([(a, left.clone()), (b, right.clone())]));
        exit.observe(BTreeSet::from([(b, right.clone())]));
        assert_eq!(exit.receipt(a), Some(false));
        assert_eq!(exit.receipt(b), Some(true));
        exit.observe(BTreeSet::from([(b, left.clone())]));
        assert_eq!(exit.receipt(b), Some(false));

        let mut empty_first = ScopeEndpoint::default();
        empty_first.observe(BTreeSet::new());
        empty_first.observe(BTreeSet::from([(a, left)]));
        assert_eq!(empty_first.receipt(a), Some(false));
        assert_eq!(empty_first.receipt(b), None);
    }

    #[test]
    fn aggregate_value_deadlines_preserve_consumers_but_remove_dead_branch_history() {
        let mut facts = AggregateFlowFacts::default();
        let ordinary = [0, 1, 2, 3, 4, 5, 6, 7];
        assert!(matches!(facts.value_deadlines(&ordinary), std::borrow::Cow::Borrowed(_)));
        facts.opaque_container_inputs.insert(CfgPointId(4), vec![CfgPointId(0)]);
        facts.literals.insert(CfgPointId(5), vec![(OccurrenceOrdinal(0), CfgPointId(1))]);
        facts.installations.insert(CfgPointId(6), (CfgPointId(2), BlockPosition { block: BlockOrdinal(0), item: 0 }));
        let deadlines = facts.value_deadlines(&ordinary);
        assert_eq!(deadlines.as_ref(), &[4, 5, 6, 3, 4, 5, 6, 7]);

        let mut state = AggregateEdgeState::default();
        state.record_value(CfgPointId(0), Some(Value::RawFormal(0)), Some(&deadlines));
        state.record_value(CfgPointId(1), Some(Value::View(OwnerSource::Allocation(CfgPointId(1)))), Some(&deadlines));
        state.record_value(CfgPointId(2), Some(Value::Unknown), Some(&deadlines));
        state.pending_temporaries.insert(CfgPointId(0), ReferenceScopeId(0));
        let mut other = state.clone();
        state.record_value(CfgPointId(3), Some(Value::Plain(CfgPointId(3))), Some(&deadlines));
        other.record_value(CfgPointId(3), Some(Value::Unknown), Some(&deadlines));
        assert!(state == other);

        state.expire_before(CfgPointId(4), &deadlines);
        assert_eq!(state.earliest_value_use, Some(4));
        assert_eq!(state.values.keys().copied().collect::<Vec<_>>(), vec![CfgPointId(0), CfgPointId(1), CfgPointId(2)]);
        state.expire_before(CfgPointId(6), &deadlines);
        assert_eq!(state.earliest_value_use, Some(6));
        assert_eq!(state.values.keys().copied().collect::<Vec<_>>(), vec![CfgPointId(2)]);
        state.expire_before(CfgPointId(7), &deadlines);
        assert_eq!(state.earliest_value_use, None);
        assert!(state.values.is_empty());
        assert_eq!(state.pending_temporaries.get(&CfgPointId(0)), Some(&ReferenceScopeId(0)));
    }
}

#[cfg(test)]
#[test]
fn output_receipts_of_one_call_keep_independent_exact_scope_bindings() {
    let source = SourceIdentity::new("project".into(), "tests".into(), "src/main.w".into(), "r1".into());
    let binding = |index| ReferenceBindingId {
        source: source.clone(), function_span: ByteSpan::new(0, 200),
        declaration_span: ByteSpan::new(index, index + 1), block_span: ByteSpan::new(1, 199),
        kind: ReferenceBindingKind::Declared,
    };
    let front = binding(18);
    let back = binding(25);
    let first = OwnerSource::CallOutput(CfgPointId(4), 0);
    let second = OwnerSource::CallOutput(CfgPointId(4), 1);
    let live = BTreeSet::from([(first, front.clone()), (second, back.clone())]);
    let mut endpoint = ScopeEndpoint::default();
    endpoint.observe(live.clone());
    assert!(endpoint.always_retains(first, Some(&front)));
    assert!(endpoint.always_retains(second, Some(&back)));
    assert!(!endpoint.always_retains(first, Some(&back)));
    // With one receipt missing on an incoming edge, the other lane cannot
    // fill its role. This is abstract receipt accounting only, not Wosy code.
    endpoint.observe(BTreeSet::from([(first, front.clone())]));
    assert!(endpoint.always_retains(first, Some(&front)));
    assert!(!endpoint.always_retains(second, Some(&back)));
    let mut duplicate = ScopeEndpoint::default();
    duplicate.observe(live);
    duplicate.observe(BTreeSet::from([(first, back.clone()), (second, front.clone())]));
    assert!(!duplicate.always_retains(first, Some(&front)));
    assert!(!duplicate.always_retains(second, Some(&back)));
}


#[cfg(test)]
#[test]
fn local_multi_result_rejects_a_nonempty_owning_call_census() {
    let mut facts = AggregateFlowResult::default();
    for (lane, point) in [CfgPointId(3), CfgPointId(7)].into_iter().enumerate() {
        facts.allocation_slots.insert(point, (0, lane));
        facts.returns.insert(CfgPointId(9 + lane), BTreeSet::from([Some(OwnerSource::Allocation(point))]));
    }
    assert!(facts.has_local_multi_allocation_census(2));
    facts.calls.insert(CfgPointId(8), OccurrenceOrdinal(12));
    assert!(!facts.has_local_multi_allocation_census(2));
}


#[cfg(test)]
#[test]
fn ordered_result_initializers_accept_only_their_exact_primary_or_projection() {
    let mut facts = AggregateFlowFacts::default();
    let call = CfgPointId(4);
    let projection = CfgPointId(6);
    facts.multi_owner_calls.insert(call, (OccurrenceOrdinal(3), 2));
    facts.multi_owner_projections.insert(projection, (call, 1));
    assert!(facts.exact_multi_initializer(call, call, 0));
    assert!(facts.exact_multi_initializer(projection, call, 1));
    assert!(!facts.exact_multi_initializer(call, call, 1));
    assert!(!facts.exact_multi_initializer(projection, call, 0));
    assert!(!facts.exact_multi_initializer(projection, CfgPointId(5), 1));
    assert!(!facts.exact_multi_initializer(CfgPointId(7), call, 1));
}
