//! Extrema for an effect-free ordinary typed integer expression.
//!
//! The envelope can prove a universal result. It cannot refute one unless an
//! exact admitted tuple produces an actual disagreeing value.
use super::*;

pub(in crate::scalar) fn prove_rectangle<'a>(
    calls: &'a FunctionCallSites,
    expected: &'a ScalarType,
    domains: &[IntegerSet],
    relation: IntegerRelation,
    bound: &BigInt,
) -> Option<Option<SymbolicLiteralFailure<'a>>> {
    let (tape, output) = exact_pure_return_plan(calls, expected)?;
    if tape.casts != 0 { return None; }
    let parameters = &calls.boundary.parameters;
    let bindings = calls.boundary.checker_parameter_bindings.as_deref()?;
    if domains.len() != parameters.len() || bindings.len() != domains.len() { return None; }
    let mut axes = Vec::with_capacity(domains.len());
    let mut hulls = Vec::with_capacity(domains.len());
    let mut work = 0;
    for ((domain, parameter), binding) in domains.iter().zip(parameters).zip(bindings) {
        let (low, high) = domain.intervals().next()?;
        // Focus on the closed independent integer rectangle. The caller
        // retains ownership of other domains, including empty ones.
        if domain.interval_count() != 1 { return None; }
        charge_call_work(&mut work, 1)?;
        hulls.push((low.clone(), high.clone()));
        axes.push((binding, &parameter.ty));
    }
    charge_call_work(&mut work, tape.steps.len())?;
    let (low, high) = envelope(&tape, &hulls)?;
    if relation.accepts_closed(&low, &high, bound) { return Some(None); }
    let count = 1usize.checked_shl(u32::try_from(hulls.len()).ok()?)?;
    charge_call_work(&mut work, count.checked_mul(tape.steps.len().saturating_add(hulls.len()))?)?;
    let mut stack = Vec::new();
    for corner in 0..count {
        let point: Vec<_> = hulls.iter().enumerate().map(|(axis, (low, high))|
            if (corner >> axis) & 1 == 0 { low } else { high }).collect();
        let row = exact_integer_entry_row(&point);
        let returned = run_exact_integer_tree(&tape, &row, &mut stack)?;
        if !relation.accepts(returned.cmp(bound)) {
            return Some(Some(SymbolicLiteralFailure {
                output, returned, witness_outside_domain: false, state: row.to_vec(), axes,
            }));
        }
    }
    // E.g. a predicate excludes a value strictly inside the range. A hull
    // and the compatible corners do not prove the image visits that value.
    None
}

fn envelope(tape: &ExactIntegerTree<'_>, inputs: &[(BigInt, BigInt)]) -> Option<(BigInt, BigInt)> {
    use BinaryOperator::*;
    use ExactIntegerTreeStep::*;
    let mut stack = Vec::new();
    for step in &tape.steps {
        match *step {
            Literal(value) => stack.push((value.clone(), value.clone())),
            Axis(slot) => stack.push(inputs.get(slot)?.clone()),
            Operation(operation, layout) => {
                let (rl, rh) = stack.pop()?;
                let (ll, lh) = stack.pop()?;
                let (low, high) = match operation {
                    Add => (ll + rl, lh + rh),
                    Subtract => (ll - rh, lh - rl),
                    Multiply => {
                        let corners = [&ll * &rl, &ll * &rh, &lh * &rl, &lh * &rh];
                        (corners.iter().min()?.clone(), corners.iter().max()?.clone())
                    }
                    _ => return None,
                };
                let (_, min, max, _) = tape.layouts.get(layout)?;
                if &low < min || &high > max { return None; }
                stack.push((low, high));
            }
            Convert(_) => return None,
        }
    }
    if stack.len() != 1 { return None; }
    stack.pop()
}
