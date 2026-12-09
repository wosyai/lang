//! Translate prepared execution points into the origin dataflow vocabulary.
//! This module does not validate the language or issue a Build verdict.

use super::ownership_origins::{Assignment, Edge, Graph, Issuance, Loan, Origin, Point};
use super::ownership_prepare::{self, AccessIntent, MissingPlaceFact, PlaceRoot, PreparedPlace};
use super::{
    SemanticBindingStep, SemanticBindingValue, SemanticExecutionAddress, SemanticFact,
    SemanticFlowPoint, SemanticNode, SemanticOperation, SemanticQuery, SemanticQuerySession,
    SemanticStorageFact, SemanticType,
};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) enum OriginKey {
    Slot(SemanticStorageFact),
    Value { occurrence: usize, output: usize },
}

#[derive(Debug)]
pub(super) struct BorrowSite {
    pub(super) loan: Loan,
    pub(super) creation: Point,
    pub(super) place: PreparedPlace,
}

/// These rows describe local flow. Interprocedural effects and memory
/// materialization remain separate inputs, not guessed from a local shape.
pub(super) struct LocalOriginFacts {
    pub(super) graph: Graph,
    pub(super) keys: HashMap<OriginKey, Origin>,
    pub(super) points: HashMap<SemanticFlowPoint, Point>,
    pub(super) sites: Vec<BorrowSite>,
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
    uses: HashSet<(SemanticFlowPoint, Origin)>,
    unresolved: HashSet<OriginKey>,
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

pub(super) fn lower_local_origins(
    session: &mut SemanticQuerySession<'_>,
    root: &SemanticExecutionAddress,
) -> Result<LocalOriginFacts, LoweringError> {
    use SemanticFlowPoint as Flow;
    let access = ownership_prepare::place_accesses(session, root)?;
    // Resource-bearing bodies require actual retirement and transfer facts.
    // An experimental local graph is never an authorization to ignore them.
    if !access.resource_intents.is_empty() {
        return Err(LoweringError::UnsupportedReferenceTransport);
    }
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
        let occurrence = match row.point {
            Flow::Execute(SemanticNode::Expression(occurrence))
            | Flow::SelectInvocation { occurrence } => occurrence,
            _ => return Err(LoweringError::InvalidPoint),
        };
        let parent = match row.place.root {
            PlaceRoot::CheckedReference { value: SemanticNode::Expression(ordinal), .. } =>
                Some(lower.value(ordinal, 0)),
            PlaceRoot::CheckedReference { .. } => return Err(LoweringError::InvalidPoint),
            _ => None,
        };
        if let Some(parent) = parent {
            lower.uses.insert((row.point, parent));
        }
        if matches!(row.intent, AccessIntent::Borrow(_)) {
            let loan = Loan(sites.len());
            let destination = OriginKey::Value { occurrence, output: 0 };
            let origin = lower.origin(destination.clone());
            lower.assignment(row.point, destination, parent.into_iter().collect())?;
            lower.effects.entry(row.point).or_default().issues.push(Issuance { origin, loan });
            sites.push(BorrowSite { loan, creation: points[&row.point], place: row.place.clone() });
        }
    }

    for point in ordered_points {
        let Flow::Execute(SemanticNode::Expression(ordinal)) = point else { continue; };
        let (tag, ty, _) = ownership_prepare::operation(session, root, ordinal)?;
        if matches!(tag, SemanticOperation::Assign(_)) {
            return Err(LoweringError::UnsupportedReferenceTransport);
        }
        if !matches!(ty, SemanticType::CheckedReference { .. }) {
            continue;
        }
        let destination = OriginKey::Value { occurrence: ordinal, output: 0 };
        match tag {
            SemanticOperation::CheckedAddress(_) => (),
            SemanticOperation::ReadName => {
                let storage = ownership_prepare::read(session, SemanticQuery::Storage {
                    root: root.clone(), ordinal,
                })?;
                let SemanticFact::Storage(storage) = storage else { return Err(LoweringError::InvalidPoint); };
                if storage == SemanticStorageFact::Null {
                    lower.assignment(point, destination, Vec::new())?;
                } else {
                    let source = lower.origin(OriginKey::Slot(storage));
                    lower.uses.insert((point, source));
                    lower.assignment(point, destination, vec![source])?;
                }
            }
            // Do not equate an unmodeled producer with the empty origin.
            _ => { lower.unresolved.insert(destination); }
        }
    }

    for (point, binding) in &access.bindings {
        for receiver in &binding.receivers {
            if !matches!(receiver.ty, SemanticType::CheckedReference { .. }) {
                continue;
            }
            let SemanticBindingStep::Values { primary, secondary } = &binding.initialization else {
                return Err(LoweringError::UnsupportedReferenceTransport);
            };
            let source = if receiver.position == 0 {
                (*primary, 0)
            } else {
                match secondary.get(receiver.position - 1) {
                    Some(SemanticBindingValue::Project { output }) => (*primary, *output),
                    Some(SemanticBindingValue::Evaluate { position, occurrence }) if *position == receiver.position =>
                        (*occurrence, 0),
                    _ => return Err(LoweringError::InvalidPoint),
                }
            };
            let value = lower.value(source.0, source.1);
            lower.assignment(*point, OriginKey::Slot(receiver.storage.clone()), vec![value])?;
        }
    }

    for group in &access.block_assignments {
        if group.evaluations.outputs.len() != group.destinations.len() {
            return Err(LoweringError::InvalidPoint);
        }
        for (&(occurrence, output), place) in group.evaluations.outputs.iter().zip(&group.destinations) {
            if !matches!(place.ty, SemanticType::CheckedReference { .. }) {
                continue;
            }
            let PlaceRoot::Storage(storage) = &place.root else {
                return Err(LoweringError::UnsupportedReferenceTransport);
            };
            if !place.steps.is_empty() {
                return Err(LoweringError::UnsupportedReferenceTransport);
            }
            let value = lower.value(occurrence, output);
            lower.assignment(group.install, OriginKey::Slot(storage.clone()), vec![value])?;
        }
    }

    let produced = lower.effects.values().flat_map(|effects| {
        effects.assignments.iter().map(|assignment| assignment.destination)
    }).collect::<HashSet<_>>();
    if lower.keys.iter().any(|(key, value)| lower.unresolved.contains(key) || !produced.contains(value)) {
        return Err(LoweringError::UnsupportedReferenceTransport);
    }
    let mut uses = lower.uses.into_iter().map(|(point, origin)| (points[&point], origin)).collect::<Vec<_>>();
    uses.sort_unstable();
    let graph = Graph {
        points: points.len(),
        origins: lower.keys.len(),
        entry: points[&access.flow.entry],
        uses,
        edges: access.flow.edges.into_iter().map(|edge| {
            let effects = lower.effects.get(&edge.from);
            Edge {
                from: points[&edge.from],
                to: points[&edge.to],
                assignments: effects.map_or_else(Vec::new, |effects| effects.assignments.iter()
                    .map(|row| Assignment { destination: row.destination, sources: row.sources.clone() }).collect()),
                issues: effects.map_or_else(Vec::new, |effects| effects.issues.iter()
                    .map(|row| Issuance { origin: row.origin, loan: row.loan }).collect()),
            }
        }).collect(),
    };
    Ok(LocalOriginFacts { graph, keys: lower.keys, points, sites })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scalar::ownership_origins::{Candidate, OriginVerdict, Origins};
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
        let [first, second] = facts.sites.as_slice() else { panic!("expected two births"); };
        let mut pass = Origins::new(&facts.graph);
        assert_eq!(pass.resolve_live(Candidate { point, origin, loan: first.loan }), OriginVerdict::NotAtPoint);
        assert_eq!(pass.resolve_live(Candidate { point, origin, loan: second.loan }), OriginVerdict::ReachesPoint);
    }
}
