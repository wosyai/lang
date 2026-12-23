//! A closed inductive rule for a pure scalar recursive component: a
//! verified numeric ranking, exact return formulas, and a second pass that
//! proves every ordinary contract on the full typed entry domain.

use super::evaluate::{arbitrary_scalars, ready_inputs, EvalPurpose, NoDemands};
use super::{
    Condition, ConditionFact, DeferredCycle, Difference, EvaluationIds, ExecutionPartition, FiniteOrder, IntegerType, Memory,
    PathCondition, PlaceObservations, PreparedExecution, RegionDemand, RegionInputOutcome,
    RegionInputs, Relation, ReturnFacts, ReturningState, Term, Value,
};
use super::super::{SemanticLookup, SemanticPrimitive, SemanticTemplateId, SemanticType};
use std::collections::BTreeSet;

pub struct ExactCycleCertificate {
    outputs: Vec<ReturnFormula>,
    parameter_count: usize,
    invariant_arguments: Vec<usize>,
    repeated_corridor_rank: Option<usize>,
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

    /// Slots whose typed observed value is unchanged on every feasible
    /// recursive reentry of the certified domain. This does not remove the
    /// need to prove an attached theorem or extend its applicability.
    pub fn invariant_arguments(&self) -> &[usize] { &self.invariant_arguments }

    pub(super) fn structural_repeat_count(&self, arguments: &[Value]) -> Option<Term> {
        let Value::Integer(rank) = arguments.get(self.repeated_corridor_rank?)? else { return None; };
        Some(rank.clone())
    }

    pub fn covered_templates(&self) -> &[SemanticTemplateId] { &self.templates }
}

#[derive(Clone, Eq, PartialEq)]
enum Constant {
    Unit,
    Bool(bool),
    Integer(num_bigint::BigInt),
    Char(char),
    Float32(u32),
    Float64(u64),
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
            value if value.is_integer() => Some(Self::Integer(super::pure::exact_integer_value(path, value)?)),
            value => match super::machine_scalar::exact_scalar(path, value)? {
                Value::Char(value) => Some(Self::Char(value)),
                Value::Float32(bits) => Some(Self::Float32(bits)),
                Value::Float64(bits) => Some(Self::Float64(bits)),
                _ => None,
            },
        }
    }

    fn value(&self) -> Value {
        match self {
            Self::Unit => Value::Unit,
            Self::Bool(value) => Value::Bool(Condition::Constant(*value)),
            Self::Integer(value) => Value::Integer(Term::constant(value.clone())),
            Self::Char(value) => Value::Char(*value),
            Self::Float32(bits) => Value::Float32(*bits),
            Self::Float64(bits) => Value::Float64(*bits),
        }
    }
}

#[derive(Clone)]
enum ReturnFormula {
    Constant(Constant),
    Argument(usize),
    /// An exact numeric embedding translated by a constant. The full
    /// source ABI fits the destination ABI; this is never a guess
    /// about wrapped integer behavior on a counterexample path.
    Offset { argument: usize, offset: num_bigint::BigInt },
}

impl ReturnFormula {
    fn instantiate(&self, inputs: &[Value]) -> Option<Value> {
        match self {
            Self::Constant(constant) => Some(constant.value()),
            Self::Argument(position) => inputs.get(*position).cloned(),
            Self::Offset { argument, offset } => Some(match inputs.get(*argument)? {
                Value::Integer(value) => Value::Integer(value.translate(offset.clone())),
                Value::IntegerDifference(value) => Value::IntegerDifference(value.translate(offset.clone())),
                Value::ScaledInteger(value) => Value::ScaledInteger(value.translated(offset.clone())),
                Value::IntegerQuotient(value) => Value::IntegerQuotient(value.translated(offset.clone())),
                _ => return None,
            }),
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
    // One ranking must work for every edge, including those only exposed
    // in the subsequent inductive replay. Picking an unrelated decreasing
    // slot independently for each edge would not be well founded.
    let rankings = std::iter::once(Ranking::DeclaredLexicographic).chain(parameters.iter().enumerate()
        .filter_map(|(position, ty)| match ty {
            SemanticType::Primitive(primitive) if IntegerType::from_primitive(*primitive).is_some() =>
                Some(Ranking::IntegerAt(position)),
            _ => None,
        }))
        .filter(|ranking| base.deferred_cycles.iter().all(|cycle|
            descends(template, parameters, &root_entry.activation, cycle, *ranking)))
        .collect::<Vec<_>>();
    if rankings.is_empty() { return None; }
    let first = base.returns.first()?;
    let base_inputs = &root_entry.activation.arguments;
    if first.outputs.len() != outputs.len() { return None; }
    let candidates = outputs.iter().enumerate().map(|(output_index, output_type)| {
        let mut alternatives = Vec::new();
        if let Some(value) = Constant::observed(&first.outputs[output_index], &first.path) {
            if base.returns.iter().all(|row| row.outputs.get(output_index)
                .and_then(|candidate| Constant::observed(candidate, &row.path)).as_ref() == Some(&value))
            {
                alternatives.push(ReturnFormula::Constant(value));
            }
        }
        // A base value such as zero may also equal a live input on its
        // base path. Neither the constant nor that input is privileged
        // before the full step proves it, including every requirement.
        alternatives.extend(parameters.iter().enumerate().filter(|(position, ty)| *ty == output_type
            && base.returns.iter().all(|row| row.outputs.get(output_index).is_some_and(|value|
                row.path.same_observed_value(value, &base_inputs[*position]))))
            .map(|(position, _)| ReturnFormula::Argument(position)));
        if let SemanticType::Primitive(primitive) = output_type {
            if let Some(destination) = IntegerType::from_primitive(*primitive) {
                for (slot, source) in parameters.iter().enumerate() {
                    let SemanticType::Primitive(source) = source else { continue; };
                    let Some(source) = IntegerType::from_primitive(*source) else { continue; };
                    let offset_for = |row: &super::ClosedReturn| {
                        let output = row.outputs.get(output_index)?;
                        let separation = super::pure::integer_separation(&row.path, output, &base_inputs[slot])?;
                        let offset = separation.low?;
                        (separation.high? == offset).then_some(offset)
                    };
                    let Some(offset) = offset_for(first) else { continue; };
                    if &offset == &num_bigint::BigInt::ZERO && source.low() == destination.low()
                        && source.high() == destination.high()
                    { continue; } // The identical ABI argument was already tried.
                    if source.low() + &offset < *destination.low() || source.high() + &offset > *destination.high() {
                        continue;
                    }
                    if base.returns.iter().all(|row| offset_for(row).as_ref() == Some(&offset)) {
                        alternatives.push(ReturnFormula::Offset { argument: slot, offset });
                    }
                }
            }
        }
        (!alternatives.is_empty()).then_some(alternatives)
    }).collect::<Option<Vec<_>>>()?;

    // Search only the finite, source-derived family justified by the
    // base rows and ABI. No value-domain enumeration and no attempt cap.
    // All output lanes belong to one hypothesis: later branch behavior
    // is allowed to depend on more than one recursive return lane.
    let mut solved = None;
    'ranking: for ranking in rankings {
        let mut selection = vec![0; candidates.len()];
        loop {
            let formulas = candidates.iter().zip(&selection).map(|(row, index)| row[*index].clone()).collect::<Vec<_>>();
            let (path, inputs) = arbitrary_scalars(parameters, &PathCondition::default(), ids)?;
            if let SemanticLookup::Found(induction) = evaluator.evaluate_with_purpose(
                EvalPurpose::ProofConditioned, &root, path, ready_inputs(&inputs), ids, Memory::default(),
                PlaceObservations::default(), &mut Step { template, parameters, formulas: &formulas, ranking },
            ) {
                if induction.pending.is_empty() && induction.terminal_paths.is_empty()
                    && induction.contract_failures.is_empty() && induction.narrow_discards.is_empty()
                    && !induction.conditional_returns.is_empty() && !induction.returns.is_empty()
                    && induction.returns.iter().all(|row| matches_outputs(&formulas, &inputs, row))
                {
                    solved = Some((formulas, induction));
                    break 'ranking;
                }
            }
            let Some(next) = selection.iter().zip(&candidates).rposition(|(index, row)| index + 1 < row.len())
                else { continue 'ranking; };
            selection[next] += 1;
            selection[next + 1..].fill(0);
        }
    }
    let (formulas, induction) = solved?;
    // Every concrete helper that contributed to the judgment matters to
    // the proof observer when compressing additional recursive activations.
    let mut templates = BTreeSet::from([template.clone()]);
    let called = induction.calls.iter().map(|call| Some(call.activation.target.nominal()?.template.clone()))
        .collect::<Option<Vec<_>>>()?;
    templates.extend(called);
    // Use the complete replay under the mechanical hypothesis, not just
    // the first reached call per path in the probe. Subsequent recursive
    // sites can depend on the value returned by an earlier site.
    let parent = &induction.root_call.as_ref()?.activation;
    let invariant_arguments: Vec<_> = (0..parameters.len()).filter(|&slot| {
        induction.deferred_cycles.iter().all(|child|
            child.previous.as_ref() == Some(parent.id())
                && child.activation.arguments.get(slot).zip(parent.arguments.get(slot))
                    .is_some_and(|(after, before)| child.activation.entry_path.same_observed_value(before, after)))
    }).collect();
    let repeated_corridor_rank = repeated_corridor_rank(&base, &induction, parameters);
    Some(ExactCycleCertificate { outputs: formulas, parameter_count: parameters.len(),
        invariant_arguments, repeated_corridor_rank, templates: templates.into_iter().collect() })
}

/// Certify one structural family, stronger than just an exact output:
/// rank zero follows one base corridor; every positive rank follows one
/// recursive corridor, subtracts one, and follows one exit corridor.
fn repeated_corridor_rank(base: &ExecutionPartition, induction: &ExecutionPartition,
    parameters: &[SemanticType],
) -> Option<usize> {
    use super::TraceStep;
    let [base_return] = base.returns.as_slice() else { return None; };
    let [probe_call] = base.deferred_cycles.as_slice() else { return None; };
    let [step_call] = induction.deferred_cycles.as_slice() else { return None; };
    let [conditional] = induction.conditional_returns.as_slice() else { return None; };
    let [a, b] = induction.returns.as_slice() else { return None; };
    let (zero_row, recursive_row) = if a.trace.same_structure(&base_return.trace) { (a, b) } else { (b, a) };
    if !zero_row.trace.same_structure(&base_return.trace)
        || !step_call.trace.same_structure(&probe_call.trace)
        || !conditional.outcome.trace.could_extend_to(&recursive_row.trace)
        || !matches!(conditional.outcome.trace.newest_first().next(), Some(TraceStep::ConditionalReturn { .. }))
        || conditional.child != *step_call.activation.id()
    { return None; }

    let prove_rows = |slot: usize, execution: &ExecutionPartition,
        zero_row: &super::ClosedReturn, child: &DeferredCycle| {
        let parent = &execution.root_call.as_ref()?.activation;
        let (Value::Integer(rank), Value::Integer(next)) = (parent.arguments.get(slot)?,
            child.activation.arguments.get(slot)?) else { return None; };
        let rank_is_zero = Condition::Compare(Difference::new(rank.clone(), Term::constant(0)), Relation::Eq);
        let [zero]: [PathCondition; 1] = parent.entry_path.refine(&rank_is_zero, true).try_into().ok()?;
        let [positive]: [PathCondition; 1] = parent.entry_path.refine(&rank_is_zero, false).try_into().ok()?;
        let entry = &child.activation.entry_path;
        let one_less = Condition::Compare(Difference::new(next.clone(), rank.translate(-1)), Relation::Eq);
        (zero.covers(&zero_row.path) && zero_row.path.covers(&zero)
            && positive.covers(entry) && entry.covers(&positive)
            && entry.fact(&one_less) == ConditionFact::AlwaysTrue).then_some(())
    };
    // Other arguments may change, provided the unique corridors above
    // were proved over *all* their typed arrivals on each side of zero.
    parameters.iter().enumerate().find_map(|(slot, ty)| {
        let SemanticType::Primitive(ty) = ty else { return None; };
        if IntegerType::from_primitive(*ty)?.low() != &num_bigint::BigInt::ZERO { return None; }
        prove_rows(slot, base, base_return, probe_call)?;
        prove_rows(slot, induction, zero_row, step_call)?;
        Some(slot)
    })
}

#[derive(Clone, Copy)]
enum Ranking {
    DeclaredLexicographic,
    IntegerAt(usize),
}

struct Step<'a> {
    template: &'a SemanticTemplateId,
    parameters: &'a [SemanticType],
    formulas: &'a [ReturnFormula],
    ranking: Ranking,
}

impl RegionInputs for Step<'_> {
    fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
        -> Option<Vec<RegionInputOutcome>> { None }

    fn conditional_cycle(
        &mut self, _: &mut PreparedExecution<'_>, execution: &ExecutionPartition,
        cycle: &DeferredCycle, seed: &super::ConditionalReturnSeed, _: &mut EvaluationIds,
    ) -> Option<Vec<ReturnFacts>> {
        let seed = seed.outcome();
        let parent = &execution.root_call.as_ref()?.activation;
        if !descends(self.template, self.parameters, parent, cycle, self.ranking) || self.formulas.len() != seed.outputs.len() {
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
    parent: &super::CallActivation<Value, ()>, child: &DeferredCycle, ranking: Ranking,
) -> bool {
    if child.activation.target.nominal().map(|instance| &instance.template) != Some(template) || child.previous.as_ref() != Some(parent.id())
        || parent.arguments.len() != parameters.len() || child.activation.arguments.len() != parameters.len()
    { return false; }
    // A strict coordinate resolves only its own arrival rows. On the
    // residual equal prefix, ask the existing typed transfer about the
    // next coordinate. A proved prefix does not require establishing an
    // unrelated truncated, multiplied or otherwise changing payload.
    let mut equal_prefix = vec![child.activation.entry_path.clone()];
    for (position, ((ty, before), after)) in parameters.iter().zip(&parent.arguments).zip(&child.activation.arguments).enumerate() {
        if equal_prefix.is_empty() { return true; }
        if matches!(ranking, Ranking::IntegerAt(slot) if slot != position) { continue; }
        let SemanticType::Primitive(primitive) = ty else { return false; };
        if let Some(machine) = IntegerType::from_primitive(*primitive) {
            let mut residual = Vec::new();
            for path in equal_prefix {
                let bounded = |value| super::pure::integer_bounds(&path, value).is_some_and(|range|
                    range.low.as_ref().is_some_and(|low| low >= machine.low())
                    && range.high.as_ref().is_some_and(|high| high <= machine.high()));
                if !bounded(before) || !bounded(after) { return false; }
                let Some(less) = super::pure::integer_comparison(&path, after, before, Relation::Lt) else { return false; };
                for nondecreasing in path.refine(&less, false) {
                    let Some(equal) = super::pure::integer_comparison(
                        &nondecreasing, after, before, Relation::Eq,
                    ) else { return false; };
                    if !nondecreasing.refine(&equal, false).is_empty() { return false; }
                    residual.extend(nondecreasing.refine(&equal, true));
                }
            }
            equal_prefix = residual;
        } else {
            match (primitive, before, after) {
                (SemanticPrimitive::Bool, Value::Bool(_), Value::Bool(_))
                | (SemanticPrimitive::Unit, Value::Unit, Value::Unit) => {},
                _ if FiniteOrder::for_primitive(*primitive).is_some_and(|order|
                    FiniteOrder::of(before) == Some(order) && FiniteOrder::of(after) == Some(order)) => {},
                _ => return false,
            }
        }
    }
    equal_prefix.is_empty()
}
