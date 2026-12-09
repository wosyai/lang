//! Typed place construction for the Ownership consumer of Prepare.
//! No authored names, source spans or backend representations are used to
//! re-resolve a place. All semantic reads participate in the caller's receipt.

use super::{
    ScalarReferenceMutability, SemanticConstant, SemanticExecutionAddress, SemanticFact,
    SemanticFlow, SemanticFlowPoint, SemanticLookup, SemanticNode,
    SemanticOperandRole, SemanticOperation, SemanticProjection, SemanticQuery, SemanticQuerySession,
    SemanticStorageFact, SemanticType,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum PlaceRoot {
    Storage(SemanticStorageFact),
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

fn read(session: &mut SemanticQuerySession<'_>, query: SemanticQuery) -> Result<SemanticFact, MissingPlaceFact> {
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

fn operation(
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
                break PlaceRoot::Storage(storage);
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
    Ok(PreparedPlace { root: resolved_root, steps, ty })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum AccessIntent {
    Observe,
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

/// Collect the place-based operations that evaluate at an actual CFG point.
/// A checked address is an intent, not an issuance: the allocation state
/// may resolve the value to null on this path. Assignment effects are
/// separately staged, rather than inferred from evaluating a destination.
pub(super) fn place_accesses(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
) -> Result<(SemanticFlow, Vec<AccessOccurrence>), MissingPlaceFact> {
    let SemanticFact::Flow(flow) = read(session, SemanticQuery::Flow(root.clone()))? else {
        return Err(MissingPlaceFact::InvalidShape);
    };
    let ordinals = flow.edges.iter().flat_map(|edge| [edge.from, edge.to]).filter_map(|point| {
        match point {
            SemanticFlowPoint::Execute(SemanticNode::Expression(ordinal))
            | SemanticFlowPoint::SelectInvocation { occurrence: ordinal } => Some(ordinal),
            _ => None,
        }
    }).collect::<std::collections::BTreeSet<_>>();
    let mut rows = Vec::new();
    for ordinal in ordinals {
        let tag = match operation(session, root, ordinal) {
            Ok((operation, _, _)) => operation,
            // A caller cannot treat incomplete operation facts as a complete
            // ownership plan or as authorization for code generation.
            Err(cause) => return Err(cause),
        };
        let node = SemanticNode::Expression(ordinal);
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
        rows.push(AccessOccurrence { point, intent, place: prepare_place(session, root, place)? });
    }
    Ok((flow, rows))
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
        let (flow, rows) = place_accesses(&mut query, &root).expect("typed accesses");
        let [read] = rows.as_slice() else { panic!("expected one indexed read: {rows:?}"); };
        assert_eq!(read.intent, AccessIntent::Observe);
        assert!(flow.edges.iter().any(|edge| edge.to == read.point));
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
        assert!(query.finish().receipts().any(|receipt| matches!(receipt.query,
            SemanticQuery::Projection { .. })));
    }
}
