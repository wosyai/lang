//! Whole-binding capture placement, independent of LLVM descriptor shape.

use super::ReferenceBindingId;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct ClosureId(pub(super) usize);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Placement {
    // No captured cell is needed. The entry can be reused as a plain value.
    Empty,
    // The caller has proved that every use fits within the construction scope
    // and the declaring executions of every captured cell.
    Local,
    // Allocation/teardown is a separate obligation, not established by this
    // result. All consumers of a promoted binding must use the same cell.
    Owned,
}

#[derive(Debug, Eq, PartialEq)]
pub(super) enum PlacementError {
    UnknownClosure(ClosureId),
    UnresolvedCallableContents(ReferenceBindingId),
}

pub(super) struct CellCapture {
    pub(super) binding: ReferenceBindingId,
    // For callable-containing cells, the complete set of callable descriptors
    // that may occupy this cell over the uses of this closure. The caller
    // must resolve all relevant stores, not only the creation-time value.
    pub(super) referenced_closures: Option<BTreeSet<ClosureId>>,
}

pub(super) struct ClosureUses {
    pub(super) captures: Vec<CellCapture>,
    // True only when the actual uses fit both the creation scope and every
    // capture cell's declaring execution. Unavailable use facts use false.
    pub(super) fully_local: bool,
}

#[derive(Debug, Eq, PartialEq)]
pub(super) struct PlacementPlan {
    pub(super) closures: BTreeMap<ClosureId, Placement>,
    pub(super) promoted_cells: BTreeSet<ReferenceBindingId>,
}

pub(super) fn classify_captures(
    closures: &BTreeMap<ClosureId, ClosureUses>,
) -> Result<PlacementPlan, PlacementError> {
    let mut result = PlacementPlan {
        closures: BTreeMap::new(),
        promoted_cells: BTreeSet::new(),
    };
    let mut needs_owner = VecDeque::new();
    for (&id, closure) in closures {
        let initial = if closure.captures.is_empty() {
            Placement::Empty
        } else if closure.fully_local {
            Placement::Local
        } else {
            needs_owner.push_back(id);
            Placement::Owned
        };
        result.closures.insert(id, initial);
    }

    while let Some(id) = needs_owner.pop_front() {
        let closure = &closures[&id];
        for cell in &closure.captures {
            let providers = cell.referenced_closures.as_ref().ok_or_else(|| {
                PlacementError::UnresolvedCallableContents(cell.binding.clone())
            })?;
            result.promoted_cells.insert(cell.binding.clone());
            for target in providers {
                let placement = result.closures.get_mut(target)
                    .ok_or(PlacementError::UnknownClosure(*target))?;
                if *placement == Placement::Local {
                    *placement = Placement::Owned;
                    needs_owner.push_back(*target);
                }
            }
        }
    }
    Ok(result)
}

// This input is formed from the exact CFG, not source-order scans. A
// descriptor demand includes implicit reads through a live checked alias.
// Call arguments are demands until callee facts prove how they are used.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum DescriptorDemand {
    Observe(super::CfgPointId),
    Forward(super::CfgPointId, usize),
    Publish,
    Unresolved,
}

pub(super) type DescriptorDemands = BTreeMap<usize, Vec<DescriptorDemand>>;

/// Check that one materialization never reaches an observation after the
/// destruction of any bound cell or the end of the view's own execution.
/// A block reached for a second execution does not revive an old view.
/// `demands` must describe *all* consumers of every reachable value version;
/// an explicit empty list denotes a complete observation that the value dies.
pub(super) fn confines_view(
    cfg: &[super::ReferenceFlowPoint],
    construction: super::CfgPointId,
    ends: &BTreeSet<usize>,
    root: usize,
    demands: &DescriptorDemands,
) -> bool {
    if cfg.get(construction.0).is_none() || ends.iter().any(|&end| cfg.get(end).is_none()) {
        return false;
    }
    let mut observations = BTreeSet::new();
    let mut versions = vec![root];
    let mut known = BTreeSet::new();
    while let Some(version) = versions.pop() {
        if !known.insert(version) {
            continue;
        }
        let Some(uses) = demands.get(&version) else {
            return false;
        };
        for demand in uses {
            match *demand {
                DescriptorDemand::Observe(point) => {
                    observations.insert(point.0);
                }
                DescriptorDemand::Forward(point, version) => {
                    observations.insert(point.0);
                    versions.push(version);
                }
                DescriptorDemand::Publish | DescriptorDemand::Unresolved => return false,
            }
        }
    }
    if observations.iter().any(|&point| cfg.get(point).is_none()) {
        return false;
    }

    let mut pending = vec![(construction.0, false)];
    let mut reached = BTreeSet::new();
    let mut seen = BTreeSet::new();
    while let Some((point, ended)) = pending.pop() {
        let ended = ended || ends.contains(&point);
        if !seen.insert((point, ended)) {
            continue;
        }
        if observations.contains(&point) {
            if ended {
                return false;
            }
            reached.insert(point);
        }
        let Some(event) = cfg.get(point) else {
            return false;
        };
        pending.extend(event.successors.iter().map(|successor| (successor.0, ended)));
    }
    // A claimed demand outside the CFG region cannot discharge confinement.
    reached == observations
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scalar::ReferenceBindingKind;
    use wosy_syntax::{ByteSpan, SourceIdentity};

    fn cell(declaration: u32, providers: &[usize]) -> CellCapture {
        CellCapture {
            binding: ReferenceBindingId {
                source: SourceIdentity::new("p".into(), "pkg".into(), "f.w".into(), "r1".into()),
                declaration_span: ByteSpan::new(declaration, declaration + 1),
                block_span: ByteSpan::new(3, 100),
                function_span: ByteSpan::new(1, 101),
                kind: ReferenceBindingKind::Declared,
            },
            referenced_closures: Some(providers.iter().copied().map(ClosureId).collect()),
        }
    }

    #[test]
    fn multiple_closures_promote_one_declaring_cell_and_follow_all_provider_values() {
        let facts = BTreeMap::from([
            (ClosureId(0), ClosureUses { fully_local: false, captures: vec![cell(20, &[1, 2])] }),
            (ClosureId(1), ClosureUses { fully_local: true, captures: vec![cell(30, &[])] }),
            (ClosureId(2), ClosureUses { fully_local: true, captures: vec![cell(30, &[])] }),
            (ClosureId(3), ClosureUses { fully_local: true, captures: vec![cell(30, &[])] }),
            (ClosureId(4), ClosureUses { fully_local: false, captures: vec![] }),
        ]);
        let plan = classify_captures(&facts).unwrap();
        assert_eq!(plan.closures.values().copied().collect::<Vec<_>>(),
            [Placement::Owned, Placement::Owned, Placement::Owned, Placement::Local, Placement::Empty]);
        assert_eq!(plan.promoted_cells, BTreeSet::from([cell(20, &[]).binding, cell(30, &[]).binding]));
    }

    #[test]
    fn an_unresolved_promoted_cell_does_not_produce_a_partial_plan() {
        let mut unresolved = cell(20, &[]);
        unresolved.referenced_closures = None;
        let binding = unresolved.binding.clone();
        let facts = BTreeMap::from([
            (ClosureId(0), ClosureUses { fully_local: false, captures: vec![unresolved] }),
        ]);
        assert_eq!(classify_captures(&facts), Err(PlacementError::UnresolvedCallableContents(binding)));
    }

    #[test]
    fn ownership_requirements_reach_a_fixed_point_without_duplicate_cells() {
        let facts = BTreeMap::from([
            (ClosureId(0), ClosureUses { fully_local: false, captures: vec![cell(20, &[1])] }),
            (ClosureId(1), ClosureUses { fully_local: true, captures: vec![cell(30, &[2])] }),
            (ClosureId(2), ClosureUses { fully_local: true, captures: vec![cell(20, &[0])] }),
        ]);
        let plan = classify_captures(&facts).unwrap();
        assert!(plan.closures.values().all(|placement| *placement == Placement::Owned));
        assert_eq!(plan.promoted_cells.len(), 2);
    }

    #[test]
    fn local_view_rejects_an_observation_after_any_real_lifetime_exit() {
        use super::super::{CfgPointId, CfgPointKind, ReferenceFlowPoint, ReferenceScopeId};
        use wosy_syntax::SourceSpan;
        let id = |i| CfgPointId(i);
        let successors: &[&[usize]] = &[&[1, 2], &[3], &[4], &[], &[5], &[2]];
        let cfg = successors.iter().enumerate().map(|(i, edges)| ReferenceFlowPoint::from_fields(crate::scalar::ReferenceFlowPointWire {
            id: id(i),
            kind: if i == 4 { CfgPointKind::ScopeExit } else { CfgPointKind::Join },
            source_span: SourceSpan::new(cell(20, &[]).binding.source, ByteSpan::new(2, 3)),
            scope: ReferenceScopeId(0),
            possible_origins: None,
            successors: edges.iter().copied().map(id).collect(),
        })).collect::<Vec<_>>();
        let end = BTreeSet::from([4]);
        let safe = DescriptorDemands::from([
            (9, vec![DescriptorDemand::Forward(id(1), 10)]),
            (10, vec![DescriptorDemand::Observe(id(3))]),
        ]);
        assert!(confines_view(&cfg, id(0), &end, 9, &safe));
        let late = DescriptorDemands::from([
            (9, vec![DescriptorDemand::Forward(id(2), 10)]),
            (10, vec![DescriptorDemand::Observe(id(5))]),
        ]);
        assert!(!confines_view(&cfg, id(0), &end, 9, &late));
        let no_facts = DescriptorDemands::from([(9, vec![DescriptorDemand::Forward(id(1), 10)])]);
        assert!(!confines_view(&cfg, id(0), &end, 9, &no_facts));
        let opaque = DescriptorDemands::from([(9, vec![DescriptorDemand::Unresolved])]);
        assert!(!confines_view(&cfg, id(0), &end, 9, &opaque));
        let outward = DescriptorDemands::from([(9, vec![DescriptorDemand::Publish])]);
        assert!(!confines_view(&cfg, id(0), &end, 9, &outward));
        assert!(confines_view(&cfg, id(0), &end, 9, &DescriptorDemands::from([(9, vec![])])));
    }

}
