//! Extrema for an effect-free ordinary typed integer expression.
//!
//! The envelope can prove a universal result. It cannot refute one unless an
//! exact admitted tuple produces an actual disagreeing value.
use super::*;

pub(in crate::scalar) fn has_checked_recipe(body: &FunctionCallSites, expected: &ScalarType) -> bool {
    ordered_recipe(body, expected).is_some()
}

pub(in crate::scalar) fn exact_return_at_entry(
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
    classes: &[usize],
    relation: IntegerRelation,
    bound: &BigInt,
) -> Option<Option<SymbolicLiteralFailure<'a>>> {
    let recipe = ordered_recipe(calls, expected)?;
    let parameters = &calls.boundary.parameters;
    let bindings = calls.boundary.checker_parameter_bindings.as_deref()?;
    if domains.len() != parameters.len() || bindings.len() != domains.len() || classes.len() != domains.len() { return None; }
    let mut axes = Vec::with_capacity(domains.len());
    let mut hulls = Vec::with_capacity(domains.len());
    let mut segments = Vec::with_capacity(domains.len());
    let mut work = 0;
    let mut dimension_at = Vec::with_capacity(domains.len());
    for (slot, (((domain, parameter), binding), &class)) in domains.iter().zip(parameters).zip(bindings).zip(classes).enumerate() {
        axes.push((binding, &parameter.ty));
        if class < slot {
            dimension_at.push(*dimension_at.get(class)?);
            continue;
        }
        if class != slot { return None; }
        dimension_at.push(segments.len());
        charge_call_work(&mut work, domain.interval_count().saturating_add(1))?;
        let intervals: Vec<_> = domain.intervals().collect();
        // An empty guard belongs to the caller, which distinguishes an
        // inapplicable theorem from an established fact.
        hulls.push((intervals.first()?.0.clone(), intervals.last()?.1.clone()));
        segments.push(intervals);
    }
    let cost = recipe.terms.iter().try_fold(0usize, |cost, term| cost.checked_add(term.steps.len()))?;
    charge_call_work(&mut work, cost)?;
    let range = |recipe: &Recipe<'_>, hulls: &[(BigInt, BigInt)]| {
        let original = dimension_at.iter().map(|dimension| hulls[*dimension].clone()).collect::<Vec<_>>();
        recipe.range(&original, classes)
    };
    if range(&recipe, &hulls).is_some_and(|(low, high)| relation.accepts_closed(&low, &high, bound)) {
        return Some(None);
    }
    // Each axis is a normalized union of disjoint typed intervals. Their
    // Cartesian product covers exactly the guard, without filling holes.
    let regions = segments.iter().try_fold(1usize, |n, part| n.checked_mul(part.len()))?;
    let count = 1usize.checked_shl(u32::try_from(hulls.len()).ok()?)?;
    let mut complete = true;
    for mut region in 0..regions {
        charge_call_work(&mut work, cost.checked_add(hulls.len())?)?;
        for (hull, part) in hulls.iter_mut().zip(&segments) {
            let (low, high) = part[region % part.len()];
            region /= part.len();
            *hull = (low.clone(), high.clone());
        }
        if range(&recipe, &hulls).is_some_and(|(low, high)| relation.accepts_closed(&low, &high, bound)) {
            continue;
        }
        charge_call_work(&mut work, count.checked_mul(cost.checked_add(hulls.len())?)?)?;
        for corner in 0..count {
            let point: Vec<_> = dimension_at.iter().map(|&axis| {
                let (low, high) = &hulls[axis];
                if (corner >> axis) & 1 == 0 { low } else { high }
            }).collect();
            let row = exact_integer_entry_row(&point);
            if let Some(returned) = recipe.exact(&row).filter(|value| !relation.accepts(value.cmp(bound))) {
                return Some(Some(SymbolicLiteralFailure {
                    output: recipe.output, returned, witness_outside_domain: false,
                    state: IntegerInputs(vec![row]), axes,
                }));
            }
        }
        // A hull and its corners do not prove the image visits, or omits,
        // a point strictly inside the overapproximation.
        complete = false;
    }
    complete.then_some(None)
}

struct Recipe<'a> {
    terms: Vec<ExactIntegerTree<'a>>,
    output: super::super::ByteSpan,
}

impl Recipe<'_> {
    fn range(&self, inputs: &[(BigInt, BigInt)], classes: &[usize]) -> Option<(BigInt, BigInt)> {
        let mut identities = HashMap::new();
        let mut environment = inputs.iter().zip(classes).map(|((low, high), &axis)| {
            let id = intern(&mut identities, ValueIdentity::Axis(axis));
            (low.clone(), high.clone(), id)
        }).collect::<Vec<_>>();
        if environment.len() != inputs.len() { return None; }
        let (returned, initializers) = self.terms.split_last()?;
        for term in initializers {
            environment.push(envelope(term, &environment, &mut identities)?);
        }
        let (low, high, _) = envelope(returned, &environment, &mut identities)?;
        Some((low, high))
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
        return Some(Recipe { terms: vec![term], output });
    }
    let st = &body.structure;
    if integer_tail_type(body)? != expected || !body.checker_pure_calling_frame()
        || !body.callable_escapes.is_empty() || !st.module_storage_uses.is_empty()
        || !st.checker_direct_targets.is_empty() || !body.assignments.is_empty()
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
        let term = exact_integer_tree_mode(body, &roots, outputs.primary, &recv.ty, true)?;
        roots.add(binding, &recv.ty);
        terms.push(term);
    }
    let term = exact_integer_tree_mode(body, &roots, slot.expression, expected, true)?;
    terms.push(term);
    let casts = terms.iter().try_fold(0usize, |count, term| count.checked_add(term.casts))?;
    if casts != body.call_occurrences.len() { return None; }
    Some(Recipe { terms, output: slot.span })
}

#[derive(Eq, Hash, PartialEq)]
enum ValueIdentity<'a> {
    Axis(usize),
    Integer(&'a BigInt),
    Operation { operation: u8, left: usize, right: usize, min: &'a BigInt, max: &'a BigInt },
    Conversion { input: usize, min: &'a BigInt, max: &'a BigInt },
}

fn intern<'a>(identities: &mut HashMap<ValueIdentity<'a>, usize>, identity: ValueIdentity<'a>) -> usize {
    let next = identities.len();
    *identities.entry(identity).or_insert(next)
}

type IntervalValue = (BigInt, BigInt, usize);

fn envelope<'a>(
    tape: &'a ExactIntegerTree<'a>, inputs: &[IntervalValue], identities: &mut HashMap<ValueIdentity<'a>, usize>,
) -> Option<IntervalValue> {
    use BinaryOperator::*;
    use ExactIntegerTreeStep::*;
    let mut stack = Vec::new();
    for step in &tape.steps {
        match *step {
            Literal(value) => {
                let key = intern(identities, ValueIdentity::Integer(value));
                stack.push((value.clone(), value.clone(), key));
            }
            Axis(slot) => stack.push(inputs.get(slot)?.clone()),
            Operation(operation, layout) => {
                let (rl, rh, right_key) = stack.pop()?;
                let (ll, lh, left_key) = stack.pop()?;
                // This identifies a value from the same validated input
                // expression; equal ranges alone do not create identity.
                let same_value = left_key == right_key;
                let (low, high) = match operation {
                    Add => (ll + rl, lh + rh),
                    Subtract if same_value => (BigInt::default(), BigInt::default()),
                    Subtract => (ll - rh, lh - rl),
                    Multiply if same_value => {
                        let first = &ll * &ll;
                        let last = &lh * &lh;
                        let zero = BigInt::default();
                        let low = if ll <= zero && lh >= zero { &zero } else { (&first).min(&last) };
                        (low.clone(), first.max(last))
                    }
                    Multiply => {
                        let corners = [&ll * &rl, &ll * &rh, &lh * &rl, &lh * &rh];
                        (corners.iter().min()?.clone(), corners.iter().max()?.clone())
                    }
                    _ => return None,
                };
                let (_, min, max, _) = tape.layouts.get(layout)?;
                if &low < min || &high > max { return None; }
                // Each source operation must first fit its own type. There
                // is no equivalence for distinct overflow or conversion
                // behavior, even if two terminal envelopes happen to match.
                let (tag, left, right) = match operation {
                    Subtract => (0, left_key, right_key),
                    Add => (1, left_key.min(right_key), left_key.max(right_key)),
                    Multiply => (2, left_key.min(right_key), left_key.max(right_key)),
                    _ => return None,
                };
                let key = intern(identities, ValueIdentity::Operation {
                    operation: tag, left, right, min, max,
                });
                stack.push((low, high, key));
            }
            Convert(layout) => {
                let (low, high, input) = stack.pop()?;
                let (_, min, max, modulus) = tape.layouts.get(layout)?;
                if &low >= min && &high <= max {
                    stack.push((low, high, input));
                    continue;
                }
                let converted_low = reinterpret_exact_integer(low.clone(), min, max, modulus);
                let converted_high = reinterpret_exact_integer(high.clone(), min, max, modulus);
                // Conversion is a translation if the entire original interval
                // lies in one consecutive modular segment. Crossing a fold
                // needs a wider envelope; the exact tape is used for witnesses.
                let (converted_low, converted_high) =
                    if &high - &low == &converted_high - &converted_low {
                        (converted_low, converted_high)
                    } else {
                        (min.clone(), max.clone())
                    };
                let key = intern(identities, ValueIdentity::Conversion { input, min, max });
                stack.push((converted_low, converted_high, key));
            },
        }
    }
    if stack.len() != 1 { return None; }
    stack.pop()
}
