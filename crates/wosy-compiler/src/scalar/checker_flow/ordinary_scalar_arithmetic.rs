//! Extrema for an effect-free ordinary typed integer expression.
//!
//! The envelope can prove a universal result. It cannot refute one unless an
//! exact admitted tuple produces an actual disagreeing value.
use super::*;
mod difference_bounds;
use difference_bounds::{Arc as OrderArc, DifferenceBounds};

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

#[derive(Clone, Copy)]
pub(in crate::scalar) enum RectangleBound<'a> {
    Literal(&'a BigInt),
    Entry(usize, Option<&'a IntegerAffineTransform>),
}

pub(in crate::scalar) fn prove_rectangle<'a>(
    calls: &'a FunctionCallSites,
    expected: &'a ScalarType,
    domains: &[IntegerSet],
    classes: &[usize],
    orders: &[(usize, IntegerRelation, usize, BigInt)],
    relation: IntegerRelation,
    bound: RectangleBound<'_>,
) -> Option<(bool, Option<SymbolicLiteralFailure<'a>>)> {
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
    let zero = BigInt::default();
    let (entry, comparison_bound) = match bound {
        RectangleBound::Literal(bound) => (None, bound),
        RectangleBound::Entry(slot, transform) => (Some((slot, transform)), &zero),
    };
    let bounds_have_type = |hulls: &[(BigInt, BigInt)]| -> Option<bool> {
        let Some((slot, Some(transform))) = entry else { return Some(true); };
        let axis = *dimension_at.get(slot)?;
        let (low, high) = hulls.get(axis)?;
        let ty = &parameters.get(slot)?.ty;
        // These endpoints are from the admitted region, not from the
        // independent pre-guard type/domain. An order-only guard can
        // rule out unrepresentable transformed values.
        Some([low, high].into_iter().all(|end| super::super::typecheck::integer_literal_fits_type(
            &transform.apply_point(end), ty,
        )))
    };
    let entry_dimension = match entry {
        Some((slot, transform)) => Some((*dimension_at.get(slot)?, transform)),
        None => None,
    };
    let range = |recipe: &Recipe<'_>, hulls: &[(BigInt, BigInt)], closed: Option<&DifferenceBounds>| {
        let original = dimension_at.iter().map(|dimension| hulls[*dimension].clone()).collect::<Vec<_>>();
        recipe.range(&original, classes, &dimension_at, closed, entry)
    };
    let violates = |returned: &BigInt, coordinates: &[&BigInt]| {
        let ordering = match entry_dimension {
            Some((dimension, Some(transform))) => returned.cmp(&transform.apply_point(coordinates[dimension])),
            Some((dimension, None)) => returned.cmp(coordinates[dimension]),
            None => returned.cmp(comparison_bound),
        };
        !relation.accepts(ordering)
    };
    if orders.is_empty() && bounds_have_type(&hulls)? && range(&recipe, &hulls, None)
        .is_some_and(|(low, high)| relation.accepts_closed(&low, &high, comparison_bound))
    {
        return Some((true, None));
    }
    let regions = segments.iter().try_fold(1usize, |n, part| n.checked_mul(part.len()))?;
    let order_sets = expand_orders(orders, &dimension_at, &mut work)?;
    let point_work = cost.checked_add(domains.len())?;
    let mut applicable = false;
    let witness = |coordinates: &[&BigInt]| {
        let point: Vec<_> = dimension_at.iter().map(|&axis| coordinates[axis]).collect();
        let row = exact_integer_entry_row(&point);
        recipe.exact(&row).map(|value| (value, row))
    };
    let rejected = |returned, row| SymbolicLiteralFailure {
        output: recipe.output, returned, witness_outside_domain: false,
        state: IntegerInputs(vec![row]), axes: axes.clone(),
    };
    for mut region in 0..regions {
        charge_call_work(&mut work, point_work)?;
        for (hull, part) in hulls.iter_mut().zip(&segments) {
            let (low, high) = part[region % part.len()];
            region /= part.len();
            *hull = (low.clone(), high.clone());
        }
        for arcs in &order_sets {
            let mut pending = vec![(hulls.clone(), true)];
            while let Some((current, initial)) = pending.pop() {
                charge_call_work(&mut work, point_work)?;
                let closed = if arcs.is_empty() {
                    None
                } else {
                    let Some(closed) = DifferenceBounds::close(&current, arcs, &mut work)? else { continue; };
                    Some(closed)
                };
                applicable = true;
                let hulls = closed.as_ref().map_or(current, DifferenceBounds::hull);
                if !bounds_have_type(&hulls)? { return None; }
                if range(&recipe, &hulls, closed.as_ref())
                    .is_some_and(|(low, high)| relation.accepts_closed(&low, &high, comparison_bound))
                {
                    continue;
                }
                if initial {
                    if let Some(closed) = &closed {
                        for pivot in 0..=hulls.len() {
                            charge_call_work(&mut work, point_work)?;
                            let actual = closed.sample(pivot)?;
                            let coordinates = actual.iter().collect::<Vec<_>>();
                            if let Some((value, row)) = witness(&coordinates).filter(|(value, _)| violates(value, &coordinates)) {
                                return Some((true, Some(rejected(value, row))));
                            }
                        }
                    } else {
                        // These concrete extremes are useful first candidates
                        // but never replace proof of the interior.
                        let width = hulls.len();
                        for choice in 0..2usize.checked_mul(width.checked_add(1)?)? {
                            charge_call_work(&mut work, point_work)?;
                            let changed = choice % (width + 1);
                            let high_side = choice > width;
                            let coordinates: Vec<_> = hulls.iter().enumerate().map(|(axis, (low, high))|
                                if (changed == axis + 1) != high_side { high } else { low }).collect();
                            if let Some((value, row)) = witness(&coordinates).filter(|(value, _)| violates(value, &coordinates)) {
                                return Some((true, Some(rejected(value, row))));
                            }
                        }
                    }
                }
                let middle: Vec<_> = hulls.iter().map(|(lo, hi)| lo + ((hi - lo) >> 1u8)).collect();
                let coordinates = middle.iter().collect::<Vec<_>>();
                let evaluated = arcs.iter().all(|arc|
                    coordinates[arc.left] - coordinates[arc.right] <= arc.limit)
                    && if let Some((value, row)) = witness(&coordinates) {
                        if violates(&value, &coordinates) {
                            return Some((true, Some(rejected(value, row))));
                        }
                        true
                    } else { false };
                let splitter = hulls.iter().enumerate().filter(|(_, (lo, hi))| lo < hi)
                    .map(|(axis, (lo, hi))| (axis, hi - lo))
                    .max_by(|left, right| left.1.cmp(&right.1)).map(|(axis, _)| axis);
                if let Some(axis) = splitter {
                    let mut lower = hulls;
                    let mut upper = lower.clone();
                    upper[axis].0 = &middle[axis] + 1u8;
                    lower[axis].1 = middle[axis].clone();
                    pending.push((upper, false));
                    pending.push((lower, false));
                } else if !evaluated {
                    // An unavailable original typed evaluation is not
                    // evidence that an admitted point cannot return.
                    return None;
                }
            }
        }
    }
    Some((applicable, None))

}

fn expand_orders(
    orders: &[(usize, IntegerRelation, usize, BigInt)], dimensions: &[usize], work: &mut usize,
) -> Option<Vec<Vec<OrderArc>>> {
    let mut result = vec![Vec::new()];
    let less = IntegerRelation::from_operator(&BinaryOperator::Less)?;
    let less_equal = IntegerRelation::from_operator(&BinaryOperator::LessEqual)?;
    let greater = IntegerRelation::from_operator(&BinaryOperator::Greater)?;
    let greater_equal = IntegerRelation::from_operator(&BinaryOperator::GreaterEqual)?;
    let distinct = IntegerRelation::from_operator(&BinaryOperator::NotEqual)?;
    let equal = IntegerRelation::from_operator(&BinaryOperator::Equal)?;
    for (left, relation, right, offset) in orders {
        let left = *dimensions.get(*left)?;
        let right = *dimensions.get(*right)?;
        let upper = |limit| OrderArc { left, right, limit };
        let lower = |limit| OrderArc { left: right, right: left, limit };
        charge_call_work(work, result.len())?;
        if *relation == distinct {
            let forward = upper(offset - 1u8);
            let reverse = lower(-offset - 1u8);
            result = result.into_iter().flat_map(|mut forward_state| {
                let mut reverse_state = forward_state.clone();
                forward_state.push(forward.clone());
                reverse_state.push(reverse.clone());
                [forward_state, reverse_state]
            }).collect();
        } else if *relation == equal {
            for state in &mut result {
                state.push(upper(offset.clone()));
                state.push(lower(-offset));
            }
        } else {
            let arc = if *relation == less { upper(offset - 1u8) }
                else if *relation == less_equal { upper(offset.clone()) }
                else if *relation == greater { lower(-offset - 1u8) }
                else if *relation == greater_equal { lower(-offset) }
                else { return None; };
            for state in &mut result { state.push(arc.clone()); }
        }
    }
    Some(result)
}


struct Recipe<'a> {
    terms: Vec<ExactIntegerTree<'a>>,
    output: super::super::ByteSpan,
}

impl Recipe<'_> {
    fn range(
        &self, inputs: &[(BigInt, BigInt)], classes: &[usize], dimensions: &[usize],
        closed: Option<&DifferenceBounds>, entry: Option<(usize, Option<&IntegerAffineTransform>)>,
    ) -> Option<(BigInt, BigInt)> {
        let mut identities = HashMap::new();
        let mut axis_by_id = HashMap::new();
        let mut environment = inputs.iter().zip(classes).zip(dimensions).map(|(((low, high), &axis), &dimension)| {
            let id = intern(&mut identities, ValueIdentity::Axis(axis));
            axis_by_id.insert(id, dimension);
            (low.clone(), high.clone(), id)
        }).collect::<Vec<_>>();
        if environment.len() != inputs.len() { return None; }
        let order = closed.map(|bounds| (bounds, &axis_by_id));
        let (returned, initializers) = self.terms.split_last()?;
        for term in initializers {
            environment.push(envelope(term, &environment, &mut identities, order)?);
        }
        let (low, high, result_key) = envelope(returned, &environment, &mut identities, order)?;
        let Some((entry, transform)) = entry else { return Some((low, high)); };
        let (entry_low, entry_high, entry_key) = environment.get(entry)?;
        // This is a mathematical comparison with the authored proof's
        // transformed entry, not an additional source integer operation.
        if let Some(reflection) = transform.filter(|transform| transform.reflected) {
            return Some((low + entry_low - &reflection.offset, high + entry_high - &reflection.offset));
        }
        let (low, high) = if result_key == *entry_key {
            (BigInt::default(), BigInt::default())
        } else if let Some(exact) = closed.and_then(|bounds|
            bounds.difference(*axis_by_id.get(&result_key)?, *dimensions.get(entry)?))
        {
            exact
        } else {
            (low - entry_high, high - entry_low)
        };
        Some(if let Some(affine) = transform {
            (low - &affine.offset, high - &affine.offset)
        } else { (low, high) })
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
    order: Option<(&DifferenceBounds, &HashMap<usize, usize>)>,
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
                let zero = BigInt::default();
                let neutral = match operation {
                    Add | Subtract if rl == zero && rh == zero => Some(left_key),
                    Add if ll == zero && lh == zero => Some(right_key),
                    _ => None,
                };
                let (low, high) = match operation {
                    Add => (ll + rl, lh + rh),
                    Subtract if same_value => (BigInt::default(), BigInt::default()),
                    Subtract => {
                        // A plain immutable alias and a value-preserving cast
                        // carry the same identity. New arithmetic and wrapping
                        // casts never get an original-axis identity.
                        order.and_then(|(bounds, axes)|
                            bounds.difference(*axes.get(&left_key)?, *axes.get(&right_key)?))
                            .unwrap_or_else(|| (ll - rh, lh - rl))
                    }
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
                let key = neutral.unwrap_or_else(|| intern(identities, ValueIdentity::Operation {
                    operation: tag, left, right, min, max,
                }));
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
