//! A closed inductive rule for a pure scalar recursive component: a
//! verified numeric ranking, an exact common return, and a second pass that
//! proves every ordinary contract on the full typed entry domain.

use super::evaluate::{arbitrary_scalars, ready_inputs, EvalPurpose, NoDemands};
use super::{
    Condition, ConditionFact, DeferredCycle, Difference, EvaluationIds, ExecutionPartition, IntegerType, Memory,
    PathCondition, PlaceObservations, PreparedExecution, RegionDemand, RegionInputOutcome,
    RegionInputs, Relation, ReturnFacts, ReturningState, Term, Value,
};
use super::super::{SemanticLookup, SemanticPrimitive, SemanticTemplateId, SemanticType};
use std::collections::BTreeSet;

pub struct ExactCycleCertificate {
    pub(super) outputs: Vec<Value>,
    pub(super) templates: Vec<SemanticTemplateId>,
}

impl ExactCycleCertificate {
    pub fn outputs(&self) -> &[Value] { &self.outputs }
    pub fn covered_templates(&self) -> &[SemanticTemplateId] { &self.templates }
}

#[derive(Clone, Eq, PartialEq)]
enum Constant {
    Unit,
    Bool(bool),
    Integer(num_bigint::BigInt),
}

impl Constant {
    fn observed(value: &Value, path: &PathCondition) -> Option<Self> {
        match value {
            Value::Unit => Some(Self::Unit),
            Value::Bool(value) => Some(Self::Bool(match path.fact(value) {
                ConditionFact::AlwaysTrue => true,
                ConditionFact::AlwaysFalse => false,
                ConditionFact::BothPossible => return None,
            })),
            Value::Integer(value) => {
                let bounds = path.integers().bounds(value);
                let low = bounds.low?;
                (bounds.high? == low).then_some(Self::Integer(low))
            }
            _ => None,
        }
    }

    fn value(&self) -> Value {
        match self {
            Self::Unit => Value::Unit,
            Self::Bool(value) => Value::Bool(Condition::Constant(*value)),
            Self::Integer(value) => Value::Integer(Term::constant(value.clone())),
        }
    }

    fn constrain(&self, input: &Value, path: &PathCondition) -> Option<Vec<PathCondition>> {
        Some(match (self, input) {
            (Self::Unit, Value::Unit) => vec![path.clone()],
            (Self::Bool(value), Value::Bool(formula)) => path.refine(formula, *value),
            (Self::Integer(value), Value::Integer(input)) => path.refine(&Condition::Compare(
                Difference::new(input.clone(), Term::constant(value.clone())), Relation::Eq), true),
            _ => return None,
        })
    }
}

pub(super) fn prove_exact_cycle(
    evaluator: &mut PreparedExecution<'_>, template: &SemanticTemplateId, ids: &mut EvaluationIds,
) -> Option<ExactCycleCertificate> {
    if template.generic_arity != 0 || !evaluator.mechanically_readonly_callable(template) { return None; }
    let SemanticType::Callable { parameters, .. } = &template.signature else { return None; };
    let root = template.clone().into();
    let (path, inputs) = arbitrary_scalars(parameters, &PathCondition::default(), ids)?;
    let SemanticLookup::Found(base) = evaluator.evaluate_with_purpose(
        EvalPurpose::SummaryProbe, &root, path, ready_inputs(&inputs), ids, Memory::default(),
        PlaceObservations::default(), &mut NoDemands,
    ) else { return None; };
    if !base.contract_failures.is_empty() || !base.narrow_discards.is_empty()
        || !base.terminal_paths.is_empty() || base.deferred_cycles.is_empty()
        || base.pending.len() != base.deferred_cycles.len()
    { return None; }
    let root_entry = base.root_call.as_ref()?;
    if !base.deferred_cycles.iter().all(|cycle| descends(template, parameters, &root_entry.activation, cycle)) {
        return None;
    }
    let constant_return = |returned: &super::ClosedReturn| returned.outputs.iter()
        .map(|value| Constant::observed(value, &returned.path)).collect::<Option<Vec<_>>>();
    let constants = constant_return(base.returns.first()?)?;
    if !base.returns.iter().all(|returned| constant_return(returned).as_ref() == Some(&constants)) {
        return None;
    }

    let (path, inputs) = arbitrary_scalars(parameters, &PathCondition::default(), ids)?;
    let SemanticLookup::Found(induction) = evaluator.evaluate_with_purpose(
        EvalPurpose::ProofConditioned, &root, path, ready_inputs(&inputs), ids, Memory::default(),
        PlaceObservations::default(), &mut Step { template, parameters, constants: &constants },
    ) else { return None; };
    if !induction.pending.is_empty() || !induction.terminal_paths.is_empty()
        || !induction.contract_failures.is_empty() || !induction.narrow_discards.is_empty()
        || induction.conditional_returns.is_empty() || induction.returns.is_empty()
        || !induction.returns.iter().all(|returned| constant_return(returned).as_ref() == Some(&constants))
    { return None; }
    // Every concrete helper that contributed to the judgment matters to
    // the proof observer when compressing additional recursive activations.
    let mut templates = BTreeSet::from([template.clone()]);
    let called = induction.calls.iter().map(|call| Some(call.activation.target.nominal()?.template.clone()))
        .collect::<Option<Vec<_>>>()?;
    templates.extend(called);
    Some(ExactCycleCertificate { outputs: constants.iter().map(Constant::value).collect(), templates: templates.into_iter().collect() })
}

struct Step<'a> {
    template: &'a SemanticTemplateId,
    parameters: &'a [SemanticType],
    constants: &'a [Constant],
}

impl RegionInputs for Step<'_> {
    fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
        -> Option<Vec<RegionInputOutcome>> { None }

    fn conditional_cycle(
        &mut self, _: &mut PreparedExecution<'_>, execution: &ExecutionPartition,
        cycle: &DeferredCycle, seed: &ReturningState<Value>, _: &mut EvaluationIds,
    ) -> Option<Vec<ReturnFacts>> {
        let parent = &execution.root_call.as_ref()?.activation;
        if !descends(self.template, self.parameters, parent, cycle) || self.constants.len() != seed.outputs.len() {
            return None;
        }
        let mut states = vec![seed.path.clone()];
        for (constant, output) in self.constants.iter().zip(&seed.outputs) {
            let mut next = Vec::new();
            for path in states {
                next.extend(constant.constrain(output, &path)?);
            }
            states = next;
        }
        Some(states.into_iter().map(|path| ReturnFacts {
            path, observations: seed.observations.clone(),
        }).collect())
    }
}

fn descends(
    template: &SemanticTemplateId, parameters: &[SemanticType],
    parent: &super::CallActivation<Value, ()>, child: &DeferredCycle,
) -> bool {
    if child.activation.target.nominal().map(|instance| &instance.template) != Some(template) || child.previous.as_ref() != Some(parent.id())
        || parent.arguments.len() != parameters.len() || child.activation.arguments.len() != parameters.len()
    { return false; }
    let mut measures = Vec::new();
    let path = &child.activation.entry_path;
    for ((ty, before), after) in parameters.iter().zip(&parent.arguments).zip(&child.activation.arguments) {
        match (ty, before, after) {
            (SemanticType::Primitive(SemanticPrimitive::Bool), Value::Bool(_), Value::Bool(_))
            | (SemanticType::Primitive(SemanticPrimitive::Unit), Value::Unit, Value::Unit) => {},
            (SemanticType::Primitive(primitive), Value::Integer(before), Value::Integer(after)) => {
                let Some(ty) = IntegerType::from_primitive(*primitive) else { return false; };
                let bounded = |term: &Term| {
                    path.integers().entails(&Difference::new(term.clone(), Term::constant(ty.low().clone())), Relation::Ge)
                        && path.integers().entails(&Difference::new(term.clone(), Term::constant(ty.high().clone())), Relation::Le)
                };
                if !bounded(before) || !bounded(after) { return false; }
                measures.push(Difference::new(after.clone(), before.clone()));
            }
            _ => return false,
        }
    }
    let mut lower = Condition::Constant(false);
    for difference in measures.into_iter().rev() {
        lower = Condition::Or(
            Box::new(Condition::Compare(difference.clone(), Relation::Lt)),
            Box::new(Condition::And(Box::new(Condition::Compare(difference, Relation::Eq)), Box::new(lower))),
        );
    }
    path.fact(&lower) == ConditionFact::AlwaysTrue
}
