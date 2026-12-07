//! Extrema for an effect-free ordinary typed integer expression.
//!
//! The envelope can prove a universal result. It cannot refute one unless an
//! exact admitted tuple produces an actual disagreeing value.
use super::*;

pub(in crate::scalar) fn has_checked_recipe(body: &FunctionCallSites, expected: &ScalarType) -> bool {
    ordered_recipe(body, expected).is_some()
}

pub(super) fn exact_return_at_entry(
    body: &FunctionCallSites, expected: &ScalarType, arguments: &[&BigInt],
) -> Option<(BigInt, super::super::ByteSpan)> {
    let recipe = ordered_recipe(body, expected)?;
    let parameters = &body.boundary.parameters;
    if parameters.len() != arguments.len() || !parameters.iter().zip(arguments).all(|(parameter, value)|
        super::super::typecheck::integer_literal_fits_type(value, &parameter.ty))
    { return None; }
    let value = recipe.exact(&exact_integer_entry_row(arguments))?;
    Some((value, recipe.output))
}

pub(in crate::scalar) fn prove_rectangle<'a>(
    calls: &'a FunctionCallSites,
    expected: &'a ScalarType,
    domains: &[IntegerSet],
    relation: IntegerRelation,
    bound: &BigInt,
) -> Option<Option<SymbolicLiteralFailure<'a>>> {
    let recipe = ordered_recipe(calls, expected)?;
    let output = recipe.output;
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
    let cost = recipe.terms.iter().try_fold(0usize, |cost, term| cost.checked_add(term.steps.len()))?;
    charge_call_work(&mut work, cost)?;
    let (low, high) = recipe.range(&hulls)?;
    if relation.accepts_closed(&low, &high, bound) { return Some(None); }
    let count = 1usize.checked_shl(u32::try_from(hulls.len()).ok()?)?;
    charge_call_work(&mut work, count.checked_mul(cost.checked_add(hulls.len())?)?)?;
    for corner in 0..count {
        let point: Vec<_> = hulls.iter().enumerate().map(|(axis, (low, high))|
            if (corner >> axis) & 1 == 0 { low } else { high }).collect();
        let row = exact_integer_entry_row(&point);
        let returned = recipe.exact(&row)?;
        if !relation.accepts(returned.cmp(bound)) {
            return Some(Some(SymbolicLiteralFailure {
                output, returned, witness_outside_domain: false, state: IntegerInputs(vec![row]), axes,
            }));
        }
    }
    // E.g. a predicate excludes a value strictly inside the range. A hull
    // and the compatible corners do not prove the image visits that value.
    None
}

struct Recipe<'a> {
    terms: Vec<ExactIntegerTree<'a>>,
    output: super::super::ByteSpan,
}

impl Recipe<'_> {
    fn range(&self, inputs: &[(BigInt, BigInt)]) -> Option<(BigInt, BigInt)> {
        let mut environment = inputs.to_vec();
        let (returned, initializers) = self.terms.split_last()?;
        for term in initializers { environment.push(envelope(term, &environment)?); }
        envelope(returned, &environment)
    }

    fn exact(&self, entry: &IntegerRow) -> Option<BigInt> {
        let mut row = entry.clone();
        let mut scratch = Vec::new();
        let (returned, initializers) = self.terms.split_last()?;
        for term in initializers {
            let value = run_exact_integer_tree(term, &row, &mut scratch)?;
            row.push(Rc::new(IntegerSet::singleton(&value)));
        }
        run_exact_integer_tree(returned, &row, &mut scratch)
    }
}

fn ordered_recipe<'a>(body: &'a FunctionCallSites, expected: &'a ScalarType) -> Option<Recipe<'a>> {
    if let Some((term, output)) = exact_pure_return_plan(body, expected) {
        if term.casts == 0 { return Some(Recipe { terms: vec![term], output }); }
        return None;
    }
    let st = &body.structure;
    if integer_tail_type(body)? != expected || !body.checker_pure_calling_frame()
        || !body.callable_escapes.is_empty() || !st.module_storage_uses.is_empty()
        || !body.call_occurrences.is_empty() || !body.assignments.is_empty()
    { return None; }
    let [block] = st.blocks.as_slice() else { return None; };
    if block.unsafe_context || st.root.0 != 0 { return None; }
    let (last, before) = block.items.split_last()?;
    if before.is_empty() { return None; }
    let BlockItemKind::FinalOutput(slot) = last.kind else { return None; };
    if slot.output != 0 { return None; }
    let formals = body.boundary.checker_parameter_bindings.as_deref()?;
    let parameters = &body.boundary.parameters;
    if formals.len() != parameters.len() { return None; }
    let mut roots = IntegerRoots::default();
    for (binding, parameter) in formals.iter().zip(parameters) {
        if !is_integer_type(&parameter.ty) || roots.lookup(binding).is_some() { return None; }
        roots.add(binding, &parameter.ty);
    }
    let mut terms = Vec::new();
    for item in before {
        let BlockItemKind::Binding(region) = &item.kind else { return None; };
        let ([recv], BindingInitialization::Outputs(outputs)) = (region.receivers(), &region.initialization)
            else { return None; };
        let binding = st.projected_integer_locals.get(&(st.root, item.position))?;
        if binding.declaration_span != recv.span || recv.position != 0
            || recv.contextual_storage.is_some() || !outputs.secondary.is_empty()
            || roots.lookup(binding).is_some() || !is_integer_type(&recv.ty)
            || st.edges.get(&(OccurrenceParent::Block(st.root),
                OccurrenceEdge::BindingRoot { item: item.position, output: 0 }))
                != Some(&OccurrenceNode::Expression(outputs.primary))
        { return None; }
        let term = exact_integer_tree(body, &roots, outputs.primary, &recv.ty)?;
        if term.casts != 0 { return None; }
        roots.add(binding, &recv.ty);
        terms.push(term);
    }
    let term = exact_integer_tree(body, &roots, slot.expression, expected)?;
    if term.casts != 0 { return None; }
    terms.push(term);
    Some(Recipe { terms, output: slot.span })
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
