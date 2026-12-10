//! Build-local symbolic evidence for selected indexed places. Never
//! replace a prepared expression with a made-up source occurrence.

use super::ownership_flow::{LocalOriginFacts, TransferTarget};
use super::ownership_prepare::{IndexRelation, PlaceStep, PreparedAccesses, PreparedPlace, ValueSource};
use super::{SemanticConstant, SemanticFlowPoint, SemanticNode, SemanticOperandRole};
use num_bigint::BigInt;
use std::collections::{BTreeSet, HashMap, HashSet};

#[derive(Default)]
pub(super) struct IndexResolutions {
    attempted: HashSet<(SemanticFlowPoint, SemanticNode)>,
    known: HashMap<(SemanticFlowPoint, SemanticNode), BigInt>,
}

pub(super) struct LiteralIndexComparison<'a> {
    pub(super) at: SemanticFlowPoint,
    pub(super) captured: (SemanticFlowPoint, SemanticNode),
    pub(super) literal: &'a BigInt,
}

impl IndexResolutions {
    pub(super) fn refine(
        &mut self,
        local: &LocalOriginFacts,
        mut query: impl FnMut(LiteralIndexComparison<'_>) -> IndexRelation,
    ) -> bool {
        if local.dynamic_references.is_empty() && local.dynamic_writes.is_empty() {
            return false;
        }
        // Author-provided selectors and literal positions only. Never
        // enumerate the numerical extent of an array or a generator.
        let mut literals = local.transfers.iter().filter_map(|row| match row.target {
            TransferTarget::Aggregate { member: SemanticOperandRole::AggregateElement(index), .. } =>
                Some(BigInt::from(index)),
            _ => None,
        }).collect::<BTreeSet<_>>();
        for place in &local.places {
            literals.extend(place.place.steps.iter().filter_map(|step| match step {
                PlaceStep::Index { constant: Some(SemanticConstant::Integer(value)), .. } => Some(value.clone()),
                _ => None,
            }));
        }
        if literals.is_empty() { return false; }
        let mut changed = false;
        let reachable = local.topology().reachable_points();
        let pending = local.dynamic_references.iter().map(|row| (row.at, row.indices.as_slice()))
            .chain(local.dynamic_writes.iter().map(|row| (row.at, row.indices.as_slice())));
        for (at, indices) in pending {
            if !local.points.get(&at).is_some_and(|point| reachable[point.0]) { continue; }
            for &index in indices {
                let captured = SemanticFlowPoint::Leave(index);
                if !matches!(index, SemanticNode::Expression(_)) || !local.points.contains_key(&captured)
                    || !self.attempted.insert((at, index))
                {
                    continue;
                }
                let mut equal = literals.iter().filter(|literal|
                    query(LiteralIndexComparison { at, captured: (captured, index), literal }) == IndexRelation::Same);
                let Some(value) = equal.next() else { continue; };
                if equal.next().is_none() {
                    self.known.insert((at, index), value.clone());
                    changed = true;
                }
            }
        }
        changed
    }

    pub(super) fn apply(&self, body: &mut PreparedAccesses) {
        let fill = |at: SemanticFlowPoint, place: &mut PreparedPlace| {
            for step in &mut place.steps {
                let PlaceStep::Index { operand, constant, .. } = step else { continue; };
                if constant.is_none() {
                    if let Some(value) = self.known.get(&(at, *operand)) {
                        *constant = Some(SemanticConstant::Integer(value.clone()));
                    }
                }
            }
        };
        for row in &mut body.value_sources {
            if let ValueSource::Place(place) = &mut row.source {
                fill(row.point, place);
            }
        }
        for row in &mut body.places {
            fill(row.point, &mut row.place);
        }
        for group in &mut body.expression_assignments {
            for place in &mut group.destinations {
                fill(group.install, place);
            }
        }
        for group in &mut body.block_assignments {
            for place in &mut group.destinations {
                fill(group.install, place);
            }
        }
    }
}
