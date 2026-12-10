//! A closed inductive rule for a pure scalar recursive component: a
//! verified numeric ranking, exact return formulas, and a second pass that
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
    outputs: Vec<ReturnFormula>,
    parameter_count: usize,
    pub(super) templates: Vec<SemanticTemplateId>,
}

impl ExactCycleCertificate {
    /// Instantiate formulas with the arguments of the exact activation
    /// being considered. Nothing in the certificate is an invocation or
    /// a fresh unconstrained result.
    pub fn outputs_for(&self, arguments: &[Value]) -> Option<Vec<Value>> {
        if arguments.len() != self.parameter_count { return None; }
        self.outputs.iter().map(|formula| formula.instantiate(arguments)).collect()
    }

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
}

enum ReturnFormula {
    Constant(Constant),
    Argument(usize),
}

impl ReturnFormula {
    fn instantiate(&self, inputs: &[Value]) -> Option<Value> {
        match self {
            Self::Constant(constant) => Some(constant.value()),
            Self::Argument(position) => inputs.get(*position).cloned(),
        }
    }
}

fn matches_outputs(
    formulas: &[ReturnFormula], inputs: &[Value], returned: &super::ClosedReturn,
) -> bool {
    formulas.len() == returned.outputs.len() && formulas.iter().zip(&returned.outputs).all(|(formula, value)|
        formula.instantiate(inputs).is_some_and(|expected| returned.path.same_observed_value(value, &expected)))
}

pub(super) fn prove_exact_cycle(
    evaluator: &mut PreparedExecution<'_>, template: &SemanticTemplateId, ids: &mut EvaluationIds,
) -> Option<ExactCycleCertificate> {
    if template.generic_arity != 0 || !evaluator.mechanically_readonly_callable(template) { return None; }
    let SemanticType::Callable { parameters, outputs } = &template.signature else { return None; };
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
    let first = base.returns.first()?;
    let base_inputs = &root_entry.activation.arguments;
    if first.outputs.len() != outputs.len() { return None; }
    let formulas = outputs.iter().enumerate().map(|(slot, output_type)| {
        if let Some(value) = Constant::observed(&first.outputs[slot], &first.path) {
            if base.returns.iter().all(|row| row.outputs.get(slot)
                .and_then(|candidate| Constant::observed(candidate, &row.path)).as_ref() == Some(&value))
            {
                return Some(ReturnFormula::Constant(value));
            }
        }
        // A value-dependent hypothesis is fitted only where all mechanical
        // base returns equal the same prepared input at its exact ABI type.
        parameters.iter().enumerate().find(|(position, ty)| *ty == output_type
            && base.returns.iter().all(|row| row.outputs.get(slot).is_some_and(|value|
                row.path.same_observed_value(value, &base_inputs[*position]))))
            .map(|(position, _)| ReturnFormula::Argument(position))
    }).collect::<Option<Vec<_>>>()?;

    let (path, inputs) = arbitrary_scalars(parameters, &PathCondition::default(), ids)?;
    let SemanticLookup::Found(induction) = evaluator.evaluate_with_purpose(
        EvalPurpose::ProofConditioned, &root, path, ready_inputs(&inputs), ids, Memory::default(),
        PlaceObservations::default(), &mut Step { template, parameters, formulas: &formulas },
    ) else { return None; };
    if !induction.pending.is_empty() || !induction.terminal_paths.is_empty()
        || !induction.contract_failures.is_empty() || !induction.narrow_discards.is_empty()
        || induction.conditional_returns.is_empty() || induction.returns.is_empty()
        || !induction.returns.iter().all(|returned| matches_outputs(&formulas, &inputs, returned))
    { return None; }
    // Every concrete helper that contributed to the judgment matters to
    // the proof observer when compressing additional recursive activations.
    let mut templates = BTreeSet::from([template.clone()]);
    let called = induction.calls.iter().map(|call| Some(call.activation.target.nominal()?.template.clone()))
        .collect::<Option<Vec<_>>>()?;
    templates.extend(called);
    Some(ExactCycleCertificate { outputs: formulas, parameter_count: parameters.len(), templates: templates.into_iter().collect() })
}

struct Step<'a> {
    template: &'a SemanticTemplateId,
    parameters: &'a [SemanticType],
    formulas: &'a [ReturnFormula],
}

impl RegionInputs for Step<'_> {
    fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
        -> Option<Vec<RegionInputOutcome>> { None }

    fn conditional_cycle(
        &mut self, _: &mut PreparedExecution<'_>, execution: &ExecutionPartition,
        cycle: &DeferredCycle, seed: &ReturningState<Value>, _: &mut EvaluationIds,
    ) -> Option<Vec<ReturnFacts>> {
        let parent = &execution.root_call.as_ref()?.activation;
        if !descends(self.template, self.parameters, parent, cycle) || self.formulas.len() != seed.outputs.len() {
            return None;
        }
        let mut states = vec![seed.path.clone()];
        for (formula, output) in self.formulas.iter().zip(&seed.outputs) {
            let value = formula.instantiate(&cycle.activation.arguments)?;
            let mut next = Vec::new();
            for path in states {
                let relation = path.observed_equality_condition(output, &value)?;
                next.extend(path.refine(&relation, true));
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
