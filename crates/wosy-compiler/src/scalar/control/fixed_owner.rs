use super::projected_extents::{point_of_exact_move, ClosedProjectedOwner, EmittableProjectedBinding, EmittableProjectedBindingEvent};
use super::{BindingDefinition, BlockOrdinal, CallableBodyCallNodes, CallablePointFacts, OccurrenceOrdinal};
use crate::scalar::{CfgPointId, CfgPointKind as K, CoreOperationId, ReferenceBindingId, ReferencePlaceProjection, ReferenceScopeId, ResolvedCallTarget,
    ScalarBlock, ScalarBlockItem, ScalarExpression, ScalarReferenceCfg, ScalarStructFieldId, ScalarType};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct FixedOwnedMember {
    pub(crate) field: ScalarStructFieldId,
    pub(crate) source: ReferenceBindingId,
    pub(crate) rhs: usize,
    pub(crate) element: ScalarType,
}

pub(in crate::scalar) fn close(
    body: &ScalarBlock, nodes: &CallableBodyCallNodes<'_>, cfg: &ScalarReferenceCfg,
    facts: &CallablePointFacts,
) -> Option<ClosedProjectedOwner> {
    let mut plan = ClosedProjectedOwner::default();
    let mut owners = BTreeSet::new();
    let mut live = BTreeMap::new();
    let mut exact_moves = BTreeSet::new();
    let mut child_types = BTreeMap::new();
    for item in &body.items {
        let ScalarBlockItem::LocalBinding(binding) = item else { continue; };
        let [receiver] = binding.receivers.as_slice() else { continue; };
        let ScalarType::Array { element, length, .. } = &receiver.ty else { continue; };
        let ScalarType::Struct(row) = element.as_ref() else { continue; };
        let (block, item) = nodes.binding_position(binding)?;
        let Some(BindingDefinition::Initialized { bind, value }) =
            facts.definitions.get(&(BlockOrdinal(block), item, 0)).copied() else { continue; };
        let bound = cfg.points.get(bind.0)?;
        let K::Bind { binding: owner } = &bound.kind else { return None; };
        let kind = match &binding.value {
            ScalarExpression::ArrayLiteral { elements, .. } if *length == elements.len() as u64 => {
                let mut members = Vec::new();
                let mut fields = None;
                if facts.evaluations.get(&OccurrenceOrdinal(nodes.expression_ordinal(&binding.value)?)) != Some(&value) {
                    return None;
                }
                let row_inputs = elements.iter().map(|element| {
                    let occurrence = OccurrenceOrdinal(nodes.expression_ordinal(element)?);
                    Some(facts.projected_array_inputs.get(facts.evaluations.get(&occurrence)?))
                }).collect::<Option<Vec<_>>>()?;
                if row_inputs.iter().all(|inputs| inputs.is_none()) { continue; }
                for (element, inputs) in elements.iter().zip(row_inputs) {
                    if !matches!(element, ScalarExpression::StructLiteral { .. })
                        || nodes.checked_expression_type(element) != Some(&ScalarType::Struct(row.clone()))
                    { return None; }
                    let mut row_fields = BTreeSet::new();
                    for input in inputs? {
                        if &input.field.structure != row { return None; }
                        let K::Read { binding: source } = &cfg.points.get(input.value.0)?.kind else { return None; };
                        let transfer = point_of_exact_move(cfg, input.value)?;
                        let K::Move { ty: ScalarType::RuntimeArray { element, .. }, .. } =
                            &cfg.points.get(transfer.0)?.kind else { return None; };
                        if input.transfer != Some(transfer)
                            || facts.evaluations.get(&input.expression) != Some(&input.value)
                            || !crate::scalar::reference::aggregate::ordinary_value(element)
                            || !exact_moves.insert(transfer)
                            || child_types.insert(source.clone(), element.as_ref().clone()).is_some()
                        { return None; }
                        if !row_fields.insert(input.field.clone()) { return None; }
                        members.push(FixedOwnedMember { field: input.field.clone(), source: source.clone(),
                            rhs: input.expression.0, element: element.as_ref().clone() });
                    }
                    if fields.as_ref().is_some_and(|known| known != &row_fields) { return None; }
                    fields = Some(row_fields);
                }
                if members.is_empty() { continue; }
                live.insert(owner.clone(), receiver.ty.clone());
                EmittableProjectedBinding::FixedArray { members }
            }
            ScalarExpression::Name { .. } => {
                let Some(source) = nodes.lexical_expression_binding(&binding.value)
                    .filter(|source| owners.contains(*source)) else { continue; };
                let source_type = live.remove(source)?;
                let transfer = point_of_exact_move(cfg, value)?;
                let K::Move { ty, .. } = &cfg.points.get(transfer.0)?.kind else { return None; };
                if crate::scalar::scalar_type_identity(ty) != crate::scalar::scalar_type_identity(&source_type)
                    || crate::scalar::scalar_type_identity(&receiver.ty) != crate::scalar::scalar_type_identity(&source_type)
                    || !exact_moves.insert(transfer)
                { return None; }
                live.insert(owner.clone(), receiver.ty.clone());
                EmittableProjectedBinding::FixedArrayMove {
                    source: source.clone(), rhs: nodes.expression_ordinal(&binding.value)?,
                }
            }
            _ => continue,
        };
        if bound.scope != ReferenceScopeId(0) || receiver.name_span != owner.declaration_span
            || !owners.insert(owner.clone())
            || plan.bindings.insert((block, item, 0), vec![EmittableProjectedBindingEvent {
                owner: owner.clone(), element: element.as_ref().clone(), kind,
            }]).is_some()
        { return None; }
    }
    if live.is_empty() { return None; }
    let mut births = BTreeSet::new();
    for (&(block, item, output), definition) in &facts.definitions {
        let BindingDefinition::Allocation { bind } = *definition else { continue; };
        let point = cfg.points.get(bind.0)?;
        let K::Bind { binding: child } = &point.kind else { return None; };
        let Some(element) = child_types.get(child) else { continue; };
        let birth = facts.standard_projected_births.get(&bind)?;
        if point.scope != ReferenceScopeId(0) || !births.insert(child.clone())
            || plan.bindings.insert((block.0, item, output), vec![EmittableProjectedBindingEvent {
                owner: child.clone(), element: element.clone(),
                kind: EmittableProjectedBinding::Standard { count: birth.count.0, recover: false },
            }]).is_some()
        { return None; }
    }
    if births.len() != child_types.len() { return None; }
    let is_fixed = |owner: &ReferenceBindingId| owners.contains(owner);
    let consumed = |point: CfgPointId| point_of_exact_move(cfg, point)
        .is_some_and(|transfer| exact_moves.contains(&transfer));
    for point in &cfg.points {
        match &point.kind {
            K::Read { binding } if is_fixed(binding) && !consumed(point.id) => return None,
            K::Move { owner, .. } if (is_fixed(owner) || child_types.contains_key(owner))
                && !exact_moves.contains(&point.id) => return None,
            K::Borrow { place, loan } if is_fixed(&place.binding) => {
                // This immediate consumer observes the declared count without
                // retaining an address or changing the child inventory.
                let [consumer] = point.successors.as_slice() else { return None; };
                if !place.projections.is_empty() || loan.origin_place != *place
                    || !matches!(cfg.points.get(consumer.0).map(|point| &point.kind),
                        Some(K::Call { target: ResolvedCallTarget::Core(CoreOperationId::ArrayLen), argument_points, .. })
                            if argument_points.as_slice() == [point.id])
                { return None; }
            }
            K::Assign { target, .. } if is_fixed(&target.binding) => return None,
            K::Assign { target, .. } if child_types.contains_key(&target.binding) && target.projections.is_empty() => return None,
            K::Release { .. } | K::Invalidate { .. }
            | K::Evaluate(ScalarExpression::RawAddress { .. }) => return None,
            K::ReadPlace { candidates, .. } if candidates.iter().any(|place| is_fixed(&place.binding)) => {
                for place in candidates.iter().filter(|place| is_fixed(&place.binding)) {
                    let [ReferencePlaceProjection::Index(_), ReferencePlaceProjection::Field(
                        crate::scalar::ScalarFieldReference::Resolved(field))] = place.projections.as_slice()
                    else { return None; };
                    if plan.bindings.values().flatten().any(|event| matches!(&event.kind,
                        EmittableProjectedBinding::FixedArray { members } if members.iter().any(|member| &member.field == field)))
                    { return None; }
                }
            }
            _ => {}
        }
    }
    plan.fixed_array_releases = live.into_keys().collect();
    Some(plan)
}
