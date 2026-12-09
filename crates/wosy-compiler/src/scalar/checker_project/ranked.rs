//! Check typed self-use at each leaf of the prepared return tree. Integer
//! paths are rectangles; a bounded float rank has one exact IEEE lane.
//! No recursive call is executed here and no conclusion is installed by this pass.
use super::*;
use super::super::{
    checker_flow::charge_call_work,
    reference::{OccurrenceEdge, OccurrenceNode, OccurrenceParent, PlainNameIdentity},
    typecheck::expression_span,
};

fn charge(work: &mut usize, cost: usize) -> Result<(), ProjectCheck> {
    charge_call_work(work, cost).ok_or(ProjectCheck::Unsupported)
}

#[derive(Clone)]
struct Rectangle(Vec<IntegerSet>);

impl Rectangle {
    fn entry(
        rank: &TypedInductionRank<'_>, filter: &[CheckerPredicate], work: &mut usize,
    ) -> Result<Self, ProjectCheck> {
        let mut axes = rank.entries().map(|(slot, _)| IntegerSet::from_type(&slot.ty)
            .ok_or(ProjectCheck::Unsupported)).collect::<Result<Vec<_>, _>>()?;
        charge(work, filter.len())?;
        for atom in filter {
            match atom {
                CheckerPredicate::Boolean(false) => axes[0] = IntegerSet::default(),
                CheckerPredicate::Boolean(true) => {}
                CheckerPredicate::Integer(p) => {
                    let i = rank.entries().position(|(slot, id)| id == &p.binding && slot.ty == p.ty)
                        .ok_or(ProjectCheck::Unsupported)?;
                    charge(work, axes[i].interval_count())?;
                    axes[i] = axes[i].keep(&p.operator, &p.bound).ok_or(ProjectCheck::Unsupported)?;
                }
                CheckerPredicate::EntryDomain { binding, values } => {
                    let i = rank.entries().position(|(_, id)| id == binding).ok_or(ProjectCheck::Unsupported)?;
                    charge(work, axes[i].interval_count().saturating_add(values.interval_count()))?;
                    match axes[i].intersection(values) {
                        IntegerIntersection::Unchanged => {}
                        IntegerIntersection::Changed(kept) => axes[i] = kept,
                        IntegerIntersection::Empty => axes[i] = IntegerSet::default(),
                    }
                }
                _ => return Err(ProjectCheck::Unsupported),
            }
        }
        let rectangle = Self(axes);
        if rank.sum && rectangle.reachable() {
            let [first, second] = rectangle.0.as_slice() else { return Err(ProjectCheck::Unsupported); };
            let (first_low, first_high) = first.extremes().ok_or(ProjectCheck::Unsupported)?;
            let (second_low, second_high) = second.extremes().ok_or(ProjectCheck::Unsupported)?;
            charge(work, 1)?;
            // Every precondition state (therefore every admitted successor)
            // must evaluate the authored checked sum without overflow.
            let ty = &rank.entries().next().ok_or(ProjectCheck::Unsupported)?.0.ty;
            if !integer_literal_fits_type(&(first_low + second_low), ty)
                || !integer_literal_fits_type(&(first_high + second_high), ty)
            {
                return Err(ProjectCheck::Unsupported);
            }
        }
        Ok(rectangle)
    }

    fn reachable(&self) -> bool { self.0.iter().all(|domain| !domain.is_empty()) }

    fn split(
        mut self, rank: &TypedInductionRank<'_>, guard: &CheckerPredicate, work: &mut usize,
    ) -> Result<(Self, Self), ProjectCheck> {
        // Pay for partitioning one axis and transporting its unchanged companions.
        for axis in &self.0 { charge(work, axis.interval_count().saturating_add(1))?; }
        let (slot, yes, no) = match guard {
            CheckerPredicate::Boolean(value) => {
                let full = std::mem::take(&mut self.0[0]);
                if *value { (0, full, IntegerSet::default()) } else { (0, IntegerSet::default(), full) }
            }
            CheckerPredicate::Integer(p) => {
                let i = rank.entries().position(|(slot, id)| id == &p.binding && slot.ty == p.ty)
                    .ok_or(ProjectCheck::Unsupported)?;
                let (yes, no) = std::mem::take(&mut self.0[i]).split(&p.operator, &p.bound)
                    .ok_or(ProjectCheck::Unsupported)?;
                (i, yes, no)
            }
            _ => return Err(ProjectCheck::Unsupported),
        };
        let mut other = self.clone(); // split axis is empty here
        self.0[slot] = yes;
        other.0[slot] = no;
        Ok((self, other))
    }
}

#[derive(PartialEq)]
enum Coordinate<'a> {
    Entry,
    Offset { add: bool, magnitude: &'a BigInt },
    Literal(Cow<'a, BigInt>),
    FloatLiteral(ranked_float::Atom),
    FloatOffset { add: bool, magnitude: ranked_float::Atom },
}

impl<'a> Coordinate<'a> {
    // The same typed operand grammar is used for authored and runtime arguments.
    // The caller separately binds a runtime expression to its prepared occurrence.
    fn read(
        expr: &'a ScalarExpression, ty: &ScalarType, is_entry: impl Fn(&ScalarExpression) -> bool,
    ) -> Result<Self, ProjectCheck> {
        if matches!(ty, ScalarType::F32 | ScalarType::F64) {
            if is_entry(expr) { return Ok(Self::Entry); }
            if let Some(literal) = ranked_float::Atom::literal(expr, ty) { return Ok(Self::FloatLiteral(literal)); }
            let ScalarExpression::Binary { operator, left, right, .. } = expr else { return Err(ProjectCheck::Unsupported); };
            if is_entry(left) && matches!(operator, BinaryOperator::Add | BinaryOperator::Subtract) {
                let magnitude = ranked_float::Atom::literal(right, ty).ok_or(ProjectCheck::Unsupported)?;
                return Ok(Self::FloatOffset { add: *operator == BinaryOperator::Add, magnitude });
            }
            return Err(ProjectCheck::Unsupported);
        }
        if let Some(literal) = concrete_integer_literal(expr) {
            if integer_literal_fits_type(&literal, ty) { return Ok(Self::Literal(literal)); }
        } else if is_entry(expr) {
            return Ok(Self::Entry);
        } else if let ScalarExpression::Binary { operator, left, right, .. } = expr {
            if let ScalarExpression::Integer { value, .. } = right.as_ref() {
                if matches!(operator, BinaryOperator::Add | BinaryOperator::Subtract)
                    && value.sign() != num_bigint::Sign::Minus && integer_literal_fits_type(value, ty) && is_entry(left)
                {
                    return Ok(Self::Offset { add: *operator == BinaryOperator::Add, magnitude: value });
                }
            }
        }
        Err(ProjectCheck::Unsupported)
    }
}

fn self_use<'a>(
    name: &str, item: &'a ScalarBlockItem, terminated: bool,
    typed: &TypedProofPostcondition<'_>, rank: &TypedInductionRank<'_>,
) -> Result<Vec<Coordinate<'a>>, ProjectCheck> {
    let ScalarBlockItem::Expression(ScalarExpression::Call {
        receiver: Some(core), name: instruction, type_arguments: outer_types, arguments: outer, ..
    }) = item else { return Err(ProjectCheck::Unsupported); };
    let [ScalarExpression::Call { receiver: None, name: cited, arguments, type_arguments, .. }] = outer.as_slice()
        else { return Err(ProjectCheck::Unsupported); };
    if !terminated || core != "core" || instruction != "use"
        || cited != name || !type_arguments.is_empty() || !outer_types.is_empty()
        || arguments.len() != typed.input_names.len() || arguments.len() != rank.entries().count()
    {
        return Err(ProjectCheck::Unsupported);
    }
    rank.entries().map(|(slot, _)| {
        let entry = typed.input_names.get(slot.ordinal).ok_or(ProjectCheck::Unsupported)?;
        Coordinate::read(&arguments[slot.ordinal], &slot.ty,
            |expr| matches!(expr, ScalarExpression::Name { name, .. } if name == entry))
    }).collect()
}

fn typed_tail_coordinates<'a>(
    plan: &PlannedModuleProof<'_>, rank: &TypedInductionRank<'_>, call: OccurrenceOrdinal,
    runtime: &'a ScalarBlock, arity: usize,
) -> Result<Vec<Coordinate<'a>>, ProjectCheck> {
    let body = plan.typed.body;
    let structure = &body.structure;
    let mut outputs = runtime.final_expressions();
    let Some((expr @ ScalarExpression::Call { arguments, .. }, _)) = outputs.next() else {
        return Err(ProjectCheck::Unsupported);
    };
    let signature = body.checked_call_signatures.get(&call).ok_or(ProjectCheck::Unsupported)?;
    if outputs.next().is_some() || body.occurrences.get(call.0).map(|node| node.span) != Some(expression_span(expr))
        || body.resolved_call_site(call).map(|site| &site.target) != Some(plan.canonical_target)
        || signature.parameters.len() != arity || arguments.len() != arity
        || !matches!(signature.outputs.outputs.as_slice(), [output] if &output.ty == plan.typed.result_type)
    {
        return Err(ProjectCheck::Unsupported);
    }
    let operand = |parent, edge, expr: &ScalarExpression, ty: &ScalarType| {
        let OccurrenceNode::Expression(child) = structure.edges.get(&(OccurrenceParent::Expression(parent), edge))?
            else { return None; };
        (body.occurrences.get(child.0)?.span == expression_span(expr)
            && structure.checked_types.expressions.get(child) == Some(ty)).then_some(*child)
    };
    let mut coordinates = Vec::with_capacity(arity);
    for (slot, binding) in rank.entries() {
        if signature.parameters[slot.ordinal] != slot.ty { return Err(ProjectCheck::Unsupported); }
        let expr = &arguments[slot.ordinal];
        let arg = operand(call, OccurrenceEdge::CallArgument(slot.ordinal), expr, &slot.ty).ok_or(ProjectCheck::Unsupported)?;
        let name = if let ScalarExpression::Binary { left, right, .. } = expr {
            operand(arg, OccurrenceEdge::BinaryRight, right, &slot.ty).ok_or(ProjectCheck::Unsupported)?;
            operand(arg, OccurrenceEdge::BinaryLeft, left, &slot.ty).ok_or(ProjectCheck::Unsupported)?
        } else { arg };
        let actual = Coordinate::read(expr, &slot.ty, |expr| matches!(expr, ScalarExpression::Name { .. })
            && matches!(body.prepared_plain_name(name), Some(PlainNameIdentity::Lexical(id)) if id == binding))?;
        coordinates.push(actual);
    }
    Ok(coordinates)
}

// Over a typed integer rectangle both operations depend on only their
// own coordinate. Their difference is affine, so distinct extrema provide
// an exact inconsistent call or prove equality over all retained points.
fn binary_citation_identity(
    path: &RankLane, cited: &[Coordinate<'_>], actual: &[Coordinate<'_>], work: &mut usize,
) -> Result<Option<[BigInt; 2]>, ProjectCheck> {
    let (RankLane::Integers(rectangle),[first,second])=(path,cited) else {return Err(ProjectCheck::Unsupported);};
    let [real_first,real_second]=actual else {return Err(ProjectCheck::Unsupported);};
    let [left,right]=rectangle.0.as_slice() else {return Err(ProjectCheck::Unsupported);};
    let Some((ll,lh))=left.extremes() else {return Ok(None);};
    let Some((rl,rh))=right.extremes() else {return Ok(None);};
    let evaluate=|operand:&Coordinate<'_>, start:&BigInt|->Result<BigInt,ProjectCheck>{
        Ok(match operand {
            Coordinate::Entry=>start.clone(),
            Coordinate::Literal(value)=>value.as_ref().clone(),
            Coordinate::Offset {add:true,magnitude}=>start+*magnitude,
            Coordinate::Offset {add:false,magnitude}=>start-*magnitude,
            _=>return Err(ProjectCheck::Unsupported),
        })
    };
    for point in [[ll,rl],[lh,rh]] {
        charge(work,8)?;
        if evaluate(first,point[0])?!=evaluate(real_first,point[0])?
            || evaluate(second,point[1])?!=evaluate(real_second,point[1])? {
            return Ok(Some(point.map(Clone::clone)));
        }
    }
    Ok(None)
}

// Each expression consumes only its own coordinate. Thus whenever an earlier
// axis can tie, *all* values in the next axis are possible on that tie.
fn transition(
    rank: &TypedInductionRank<'_>, entry: &Rectangle, path: &Rectangle, arguments: &[Coordinate<'_>], work: &mut usize,
) -> Result<InductionPremise, ProjectCheck> {
    if !path.reachable() { return Ok(InductionPremise::Unreachable); }
    use std::cmp::Ordering;
    if arguments.len() != rank.entries().len() || entry.0.len() != arguments.len()
        || path.0.len() != arguments.len()
    { return Err(ProjectCheck::Unsupported); }
    let mut decisive: Option<(usize, Ordering)> = None;
    let mut sum_delta = rank.sum.then(BigInt::default);
    // Authenticate every actual call argument and its guard, even if a
    // coordinate is not ranked or an earlier coordinate already descends.
    for (i, ((slot, _), arg)) in rank.entries().zip(arguments).enumerate() {
        let domain = &entry.0[i];
        let active = &path.0[i];
        let (low, high) = active.extremes().ok_or(ProjectCheck::Unsupported)?;
        let compared = match arg {
            Coordinate::Entry => Ordering::Equal,
            Coordinate::Literal(value) => {
                charge(work, domain.interval_count())?;
                if !domain.contains(value) { return Ok(InductionPremise::CalleeWhereUnproved); }
                if let Some(delta) = &mut sum_delta {
                    charge(work, 1)?;
                    *delta += value.as_ref() - low;
                }
                value.as_ref().cmp(low)
            }
            Coordinate::Offset { add, magnitude } => {
                let moved = |x: &BigInt| if *add { x + *magnitude } else { x - *magnitude };
                let (min, max) = integer_bounds(&slot.ty).ok_or(ProjectCheck::Unsupported)?;
                if moved(low) < min || moved(high) > max { return Ok(InductionPremise::NotStrict); }
                let probes = (usize::BITS - domain.interval_count().leading_zeros()) as usize + 1;
                charge(work, active.interval_count().saturating_mul(probes))?;
                if !active.intervals().all(|(lo, hi)| domain.covers_closed(&moved(lo), &moved(hi))) {
                    return Ok(InductionPremise::CalleeWhereUnproved);
                }
                if let Some(delta) = &mut sum_delta {
                    charge(work, 1)?;
                    if *add { *delta += *magnitude; } else { *delta -= *magnitude; }
                }
                moved(low).cmp(low)
            }
            Coordinate::FloatLiteral(_) | Coordinate::FloatOffset { .. } => return Err(ProjectCheck::Unsupported),
        };
        if compared != Ordering::Equal {
            if let Some(priority) = rank.priorities[i] {
                if decisive.is_none_or(|(current, _)| priority < current) {
                    decisive = Some((priority, compared));
                }
            }
        }
    }
    if let Some(max_delta) = sum_delta {
        // These coordinate changes use independent input axes, so their
        // maxima are simultaneously attainable at a guarded path point.
        return Ok(if max_delta.sign() == num_bigint::Sign::Minus { InductionPremise::Established }
            else { InductionPremise::NotStrict });
    }
    // The earliest possible non-tie in declared measure order decides,
    // but every argument above was still authenticated at its source slot.
    Ok(if decisive.is_some_and(|(_, comparison)| comparison == Ordering::Less) {
        InductionPremise::Established
    } else {
        InductionPremise::NotStrict
    })
}

#[derive(Clone)]
enum RankLane {
    Integers(Rectangle),
    Float(ranked_float::Lane),
}

impl RankLane {
    fn reachable(&self) -> bool {
        match self {
            Self::Integers(rectangle) => rectangle.reachable(),
            Self::Float(lane) => lane.reachable(),
        }
    }

    // An authored show is an obligation, never a filter. Check that its
    // complement has no active entry without changing the incoming lane.
    fn proves_entry_show(
        &self, claim: &ScalarExpression, typed: &TypedProofPostcondition<'_>,
        rank: &TypedInductionRank<'_>, work: &mut usize,
    ) -> Result<bool, ProjectCheck> {
        match self {
            Self::Integers(path) => {
                let predicate = proof_input_condition::<true>(claim, &typed.input_names, typed.body, false)?;
                charge(work, path.0.len())?;
                match predicate {
                    CheckerPredicate::Boolean(value) => Ok(value || !path.reachable()),
                    CheckerPredicate::Integer(p) => {
                        let axis = rank.entries().position(|(slot, key)| slot.ty == p.ty && *key == p.binding)
                            .and_then(|slot| path.0.get(slot)).ok_or(ProjectCheck::Unsupported)?;
                        let opposite = IntegerRelation::from_operator(&p.operator)
                            .ok_or(ProjectCheck::Unsupported)?.complement();
                        charge(work, axis.interval_count())?;
                        Ok(!path.reachable() || axis.keep_relation(opposite, &p.bound).is_empty())
                    }
                    _ => Err(ProjectCheck::Unsupported),
                }
            }
            Self::Float(path) => {
                let (axis, _) = rank.float_entry().ok_or(ProjectCheck::Unsupported)?;
                let entry_name = typed.input_names.get(axis.ordinal).ok_or(ProjectCheck::Unsupported)?;
                let guard = ranked_float::Guard::from_expression(claim, &axis.ty, |expr|
                    matches!(expr, ScalarExpression::Name { name, .. } if name == entry_name))
                    .ok_or(ProjectCheck::Unsupported)?;
                Ok(!path.keep(&guard, false, work)?.reachable())
            }
        }
    }

    fn transition(
        &self, entry: &Self, rank: &TypedInductionRank<'_>, arguments: &[Coordinate<'_>], work: &mut usize,
    ) -> Result<InductionPremise, ProjectCheck> {
        match (self, entry) {
            (Self::Integers(path), Self::Integers(entry)) => transition(rank, entry, path, arguments, work),
            (Self::Float(path), Self::Float(entry)) => match arguments {
                [_] if !path.reachable() => Ok(InductionPremise::Unreachable),
                [Coordinate::Entry] => Ok(InductionPremise::NotStrict),
                [Coordinate::FloatLiteral(value)] => path.literal_transition(entry, *value, work),
                [Coordinate::FloatOffset { add, magnitude }] => path.offset_transition(entry, *magnitude, *add, work),
                _ => Err(ProjectCheck::Unsupported),
            },
            _ => Err(ProjectCheck::Unsupported),
        }
    }
}

/// Captures only authenticated runtime operands, never a proved result.
pub(super) struct CappedTailRecipe {
    pub(super) target: PreparedCallable,
    pub(super) site: OccurrenceOrdinal,
    pub(super) forwarder: Option<(PreparedCallable, OccurrenceOrdinal)>,
    operations: Vec<IntegerTailOperand>,
    rank_axes: Vec<usize>,
    domains: Vec<IntegerSet>,
}

enum IntegerTailOperand { Entry, Offset(bool, BigInt), Literal(BigInt) }

impl CappedTailRecipe {
    pub(super) fn work(&self) -> Option<usize> {
        self.domains.iter().try_fold(self.operations.len(), |n, d| n.checked_add(d.interval_count().checked_add(1)?))
    }

    pub(super) fn accepts(&self, tuple: &[&BigInt]) -> bool {
        self.domains.len() == tuple.len() && self.domains.iter().zip(tuple).all(|(domain, v)| domain.contains(v))
    }

    pub(super) fn compute(
        &self, body: &FunctionCallSites, cursor: &ExactCallCursor<'_>, types: &[ScalarType],
    ) -> Option<Vec<BigInt>> {
        let bindings = body.boundary.checker_parameter_bindings.as_deref()?;
        if self.operations.len() != types.len() || bindings.len() != types.len() || body.boundary.parameters.len() != types.len() {
            return None;
        }
        let old = types.iter().zip(bindings).zip(&body.boundary.parameters).map(|((ty, binding), slot)| {
            if &slot.ty != ty || !is_integer_type(ty) { return None; }
            cursor.contextual_singleton(binding, ty)
        }).collect::<Option<Vec<_>>>()?;
        if !self.accepts(&old) { return None; }
        let next = self.operations.iter().zip(&old).zip(types).map(|((op, &value), ty)| {
            let new = match op {
                IntegerTailOperand::Entry => value.clone(),
                IntegerTailOperand::Offset(true, amount) => value + amount,
                IntegerTailOperand::Offset(false, amount) => value - amount,
                IntegerTailOperand::Literal(value) => value.clone(),
            };
            integer_literal_fits_type(&new, ty).then_some(new)
        }).collect::<Option<Vec<_>>>()?;
        let strict = self.rank_axes.iter().find_map(|&slot| {
            let before = *old.get(slot)?;
            let after = next.get(slot)?;
            (before != after).then(|| after.sign() != num_bigint::Sign::Minus && after < before)
        });
        (strict == Some(true) && self.domains.iter().zip(&next).all(|(domain, value)| domain.contains(value))).then_some(next)
    }
}

pub(super) fn verify_capped_wide<'a>(
    plan: &'a PlannedModuleProof<'_>, rank: &TypedInductionRank<'_>,
) -> Result<CappedTailRecipe, ProjectCheck> {
    if rank.entries().len() < 3 || rank.float_entry().is_some() || rank.sum {
        return Err(ProjectCheck::Unsupported);
    }
    let mut captured = None;
    if !matches!(verify_impl(plan, rank, Some(&mut captured), false, None)?, RankedInductionOutcome::Premise(InductionPremise::Established)) {
        return Err(ProjectCheck::Unsupported);
    }
    captured.ok_or(ProjectCheck::Unsupported)
}

/// An exact ordinary prefix starts outside a declared proof's where
/// region. It may return on its own or reach a new applicable invocation.
/// No proof claim is used before that actual entry.
pub(super) struct BinaryOrdinaryPrefix {
    pub(super) value: BigInt,
    pub(super) steps: Vec<failure_search::PathStep>,
    pub(super) applicability: BinaryProofApplicability,
}

// An exact progression can skip only while all earlier source decisions
// remain unchanged. Stop on the first reachable where-domain entry or
// the first step outside one of the current guard intervals, whichever
// is earlier. This never uses a proof fact to justify an outside call.
fn binary_prefix_translation_count(
    types: &[ScalarType], ids: &[ReferenceBindingId], structure: &OccurrenceStructure,
    args: &[BigInt], deltas: &[BigInt; 2], guard_route: &[(OccurrenceOrdinal, bool)],
    possible_proof_domain: Option<&[IntegerSet]>, work: &mut usize,
) -> Result<u128, ProjectCheck> {
    use num_bigint::Sign::{Minus, NoSign, Plus};
    let absolute = |value: &BigInt| if value.sign() == Minus { -value } else { value.clone() };
    let one = BigInt::from(1u8);
    let mut count: Option<BigInt> = None;
    for ((ty, start), delta) in types.iter().zip(args).zip(deltas) {
        if delta.sign() == NoSign { continue; }
        charge(work, 3)?;
        let (minimum, maximum) = integer_bounds(ty).ok_or(ProjectCheck::Unsupported)?;
        let width = if delta.sign() == Plus { maximum - start } else { start - minimum };
        let available = width / absolute(delta);
        count = Some(count.map_or_else(|| available.clone(), |old| old.min(available.clone())));
    }
    let Some(mut count) = count else { return Ok(1); };
    let mut guarded = false;
    for &(condition, taken) in guard_route {
        charge(work, 3)?;
        let Some(CheckerPredicate::Integer(guard)) = structure.checker_branches.get(&condition) else { continue; };
        let axis = ids.iter().position(|id| id == &guard.binding).ok_or(ProjectCheck::Unsupported)?;
        let delta = &deltas[axis];
        if delta.sign() == NoSign { continue; }
        if guard.ty != types[axis] { return Err(ProjectCheck::Unsupported); }
        let relation = IntegerRelation::from_operator(&guard.operator).ok_or(ProjectCheck::Unsupported)?;
        let domain = IntegerSet::from_type(&types[axis]).ok_or(ProjectCheck::Unsupported)?
            .keep_relation(if taken { relation } else { relation.complement() }, &guard.bound);
        let start = &args[axis];
        let (low, high) = domain.intervals().find(|(low, high)| *low <= start && start <= *high)
            .ok_or(ProjectCheck::Unsupported)?;
        let width = if delta.sign() == Plus { high - start } else { start - low };
        count = count.min(width / absolute(delta) + &one);
        guarded = true;
    }
    if !guarded || count <= one { return Ok(1); }
    if let Some(domain) = possible_proof_domain {
        if domain.len() != args.len() { return Err(ProjectCheck::Unsupported); }
        // Intersect indices, not coordinate ranges: both coordinates
        // advance the same number of times and may enter the domain at
        // different iterations or never have a simultaneous entry.
        let mut indices = IntegerSet::closed_interval(one.clone(), count.clone()).ok_or(ProjectCheck::Unsupported)?;
        for ((allowed, start), delta) in domain.iter().zip(args).zip(deltas) {
            if delta.sign() == NoSign {
                if allowed.contains(start) { continue; }
                indices = IntegerSet::default();
                break;
            }
            let step = absolute(delta);
            let mut pieces = Vec::new();
            for (lo, hi) in allowed.intervals() {
                charge(work, 3)?;
                let (first, last) = if delta.sign() == Plus { (lo - start, hi - start) }
                    else { (start - hi, start - lo) };
                if last < step { continue; }
                let first = if first <= step { one.clone() } else { (first + &step - &one) / &step };
                let last = last / &step;
                if let Some(piece) = IntegerSet::closed_interval(first, last) { pieces.push(piece); }
            }
            let axis = IntegerSet::union(pieces.iter());
            match indices.intersection(&axis) {
                IntegerIntersection::Unchanged => {}
                IntegerIntersection::Changed(remaining) => indices = remaining,
                IntegerIntersection::Empty => { indices = IntegerSet::default(); break; }
            }
        }
        if let Some((first, _)) = indices.extremes() { count = first.clone(); }
    }
    u128::try_from(count).map_err(|_| ProjectCheck::Unsupported)
}

struct BinaryPrefixPhase {
    initial: [BigInt; 2],
    last: [BigInt; 2],
    after: [BigInt; 2],
    original_guards: Vec<(OccurrenceOrdinal, bool)>,
    translated: [bool; 2],
    event_start: usize,
    call: wosy_syntax::SourceSpan,
    depth: u128,
}

enum BinaryTailPending {
    Edge(wosy_syntax::SourceSpan, u128),
    Cycle { last_call: wosy_syntax::SourceSpan, reverse_calls: Rc<Vec<(wosy_syntax::SourceSpan, u128)>>, depth: u128 },
}

impl BinaryTailPending {
    fn last_site(&self) -> &wosy_syntax::SourceSpan {
        match self { Self::Edge(site, _) | Self::Cycle { last_call: site, .. } => site }
    }
}

// A second coordinate can cycle while the first makes net progress.
// The phases below already represent exact affine segments. Translate
// their extrema by the cycle shift; prove the entire cycle keeps every
// original guard, not just the entry and exit. A possible where hit
// terminates compression before that cycle so normal stepping finds the
// exact applicable tuple, even if the phase hull was conservative.
fn binary_prefix_cycle_count(
    types: &[ScalarType], ids: &[ReferenceBindingId], structure: &OccurrenceStructure,
    phases: &[BinaryPrefixPhase], moving: usize, delta: &BigInt,
    possible_proof_domain: Option<&[IntegerSet]>, work: &mut usize,
) -> Result<u128, ProjectCheck> {
    use num_bigint::Sign::{Minus, NoSign};
    if phases.is_empty() || delta.sign() == NoSign { return Ok(0); }
    let rising = delta.sign() != Minus;
    let stride = if rising { delta.clone() } else { -delta };
    let (minimum, maximum) = integer_bounds(&types[moving]).ok_or(ProjectCheck::Unsupported)?;
    let fixed = 1 - moving;
    let mut maximum_cycles: Option<BigInt> = None;
    for phase in phases {
        charge(work, 5)?;
        if !phase.translated[moving] { return Ok(0); }
        let first = &phase.initial[moving] + delta;
        let last = &phase.last[moving] + delta;
        let after = &phase.after[moving] + delta;
        let source_low = (&first).min(&last);
        let source_high = (&first).max(&last);
        let low = source_low.min(&after);
        let high = source_high.max(&after);
        if low < &minimum || high > &maximum { return Ok(0); }
        let width = if rising { &maximum - high } else { low - &minimum };
        let width_count = width / &stride + 1u8;
        let mut limit = maximum_cycles.take().map_or(width_count.clone(), |n| n.min(width_count));
        for &(guard_site, taken) in &phase.original_guards {
            charge(work, 4)?;
            let Some(CheckerPredicate::Integer(guard)) = structure.checker_branches.get(&guard_site) else { continue; };
            if guard.binding != ids[moving] { continue; }
            if guard.ty != types[moving] { return Err(ProjectCheck::Unsupported); }
            let relation = IntegerRelation::from_operator(&guard.operator).ok_or(ProjectCheck::Unsupported)?;
            let known = IntegerSet::from_type(&guard.ty).ok_or(ProjectCheck::Unsupported)?
                .keep_relation(if taken { relation } else { relation.complement() }, &guard.bound);
            let Some((left, right)) = known.intervals().find(|(l,r)| *l <= source_low && source_high <= *r)
                else { return Ok(0); };
            let guard_room = if rising { right - source_high } else { source_low - left };
            limit = limit.min(guard_room / &stride + 1u8);
        }
        if let Some(domain) = possible_proof_domain {
            let [_, _] = domain else { return Err(ProjectCheck::Unsupported); };
            let other_first = &phase.initial[fixed];
            let other_last = &phase.last[fixed];
            if domain[fixed].first_intersection_point(other_first.min(other_last), other_first.max(other_last)).is_some() {
                for (left, right) in domain[moving].intervals() {
                    charge(work, 4)?;
                    let (first, last) = if rising { (left - source_high, right - source_low) }
                        else { (source_low - right, source_high - left) };
                    if last.sign() == Minus { continue; }
                    let end = last / &stride;
                    let start = if first.sign() == Minus { BigInt::default() } else { (first + &stride - 1u8) / &stride };
                    if start <= end { limit = limit.min(start); }
                }
            }
        }
        if limit <= BigInt::from(1u8) { return Ok(0); }
        maximum_cycles = Some(limit);
    }
    u128::try_from(maximum_cycles.ok_or(ProjectCheck::Unsupported)?).map_err(|_| ProjectCheck::Unsupported)
}

pub(super) enum BinaryCitationOperand {
    Input,
    Offset(BigInt),
    Literal(BigInt),
}

struct BinaryRankedEntryShow {
    span: wosy_syntax::SourceSpan,
    accepted_lane: Option<(usize, IntegerSet)>,
}

impl BinaryRankedEntryShow {
    fn accepts(&self, tuple: &[BigInt]) -> bool {
        self.accepted_lane.as_ref().is_some_and(|(axis, accepted)|accepted.contains(&tuple[*axis]))
    }
}

pub(super) struct BinaryCitationObligation {
    pub(super) proof: wosy_syntax::SourceSpan,
    pub(super) citation: wosy_syntax::SourceSpan,
    preconditions: Vec<BinaryRankedEntryShow>,
    pub(super) inputs: [BinaryCitationOperand; 2],
    pub(super) rank: [Option<usize>; 2],
    pub(super) sum: bool,
}

impl BinaryCitationObligation {
    pub(super) fn exact_failure(
        &self, types: &[ScalarType], actual: &[BigInt], where_domain: &[IntegerSet],
        actual_call: Option<wosy_syntax::SourceSpan>, runtime_next: &[BigInt],
    ) -> Option<Option<(Diagnostic, Option<wosy_syntax::SourceSpan>)>> {
        use std::cmp::Ordering;
        use crate::{DiagnosticLabel, DiagnosticLabelKind, DiagnosticSeverity};
        let [first, second] = actual else { return None; };
        let [kind0, kind1] = types else { return None; };
        let [domain0, domain1] = where_domain else { return None; };
        if !domain0.contains(first) || !domain1.contains(second) { return Some(None); }
        if let Some(show)=self.preconditions.iter().find(|show|!show.accepts(actual)) {
            return Some(Some((Diagnostic {
                code:String::new(), severity:DiagnosticSeverity::Error, message:"proof obligation failed".to_owned(),
                labels:vec![
                    DiagnosticLabel {kind:DiagnosticLabelKind::Primary,span:show.span.clone(),
                        message:"the authored entry proposition is false at this step".to_owned()},
                    DiagnosticLabel {kind:DiagnosticLabelKind::Secondary,span:self.proof.clone(),
                        message:"proof declaration".to_owned()},
                ], notes:vec![format!("call entry: argument 1 = {first}, argument 2 = {second}")],
            },actual_call)));
        }
        let values = [first, second];
        let next = std::array::from_fn::<_, 2, _>(|i| match &self.inputs[i] {
            BinaryCitationOperand::Input => values[i].clone(),
            BinaryCitationOperand::Offset(offset) => values[i] + offset,
            BinaryCitationOperand::Literal(literal) => literal.clone(),
        });
        let reason = if !integer_literal_fits_type(&next[0], kind0)
            || !integer_literal_fits_type(&next[1], kind1)
        {
            "this citation does not produce representable typed arguments"
        } else if !domain0.contains(&next[0]) || !domain1.contains(&next[1]) {
            "the cited arguments do not satisfy the proof's where condition"
        } else {
            let descent = if self.sum {
                &next[0] + &next[1] < first + second
            } else {
                let mut ranked = self.rank.iter().enumerate().filter_map(|(axis, priority)| {
                    (*priority).map(|order| (order, next[axis].cmp(values[axis])))
                }).filter(|(_, order)| *order != Ordering::Equal);
                ranked.by_ref().min_by_key(|(priority, _)| *priority)
                    .is_some_and(|(_, order)| order == Ordering::Less)
            };
            if descent {
                if next == runtime_next { return Some(None); }
                "the cited call does not match the recursive call used by this proof step"
            } else { "the cited step does not establish strict descent" }
        };
        Some(Some((Diagnostic {
            code: String::new(), severity: DiagnosticSeverity::Error, message: "proof obligation failed".to_owned(),
            labels: vec![
                DiagnosticLabel { kind: DiagnosticLabelKind::Primary, span: self.citation.clone(), message: reason.to_owned() },
                DiagnosticLabel { kind: DiagnosticLabelKind::Secondary, span: self.proof.clone(), message: "proof declaration".to_owned() },
            ],
            notes: vec![format!("call entry: argument 1 = {first}, argument 2 = {second}")],
        }, actual_call)))
    }
    // Called only when the current frame authenticated the citation.
    // Return the number of consecutive frames for which both original
    // tuples, the cited entry and the proof rank remain in that lane.
    fn authenticated_run(
        &self, arguments: &[BigInt], where_domain: &[IntegerSet],
        deltas: &[BigInt; 2], runtime_translates: &[bool; 2],
        candidate: u128,
    ) -> Option<u128> {
        use num_bigint::Sign::{Minus, Plus};
        let [left,right]=arguments else {return None;};
        let [left_domain,right_domain]=where_domain else {return None;};
        let values=[left,right];
        let domains=[left_domain,right_domain];
        let zero=BigInt::default();
        let mut limit=BigInt::from(candidate);
        let mut differences: [(BigInt,BigInt);2]=std::array::from_fn(|_|(BigInt::default(),BigInt::default()));
        for axis in 0..2 {
            let (next, next_slope)=match &self.inputs[axis] {
                BinaryCitationOperand::Input=>(values[axis].clone(),&deltas[axis]),
                BinaryCitationOperand::Offset(offset)=>(values[axis]+offset,&deltas[axis]),
                BinaryCitationOperand::Literal(literal)=>(literal.clone(),&zero),
            };
            let actual_slope=if runtime_translates[axis] {&deltas[axis]}else{&zero};
            if next_slope != actual_slope {return Some(1);}
            for (initial, slope) in [(values[axis],&deltas[axis]),(&next,next_slope)] {
                let (first,last)=domains[axis].intervals().find(|(first,last)|*first<=initial && initial<=*last)?;
                match slope.sign() {
                    Plus=> limit=limit.min((last-initial)/slope+1u8),
                    Minus=>limit=limit.min((initial-first)/(-slope)+1u8),
                    _=>{}
                }
            }
            differences[axis]=(next-values[axis],next_slope-&deltas[axis]);
        }
        for show in &self.preconditions {
            let (axis,accepted)=show.accepted_lane.as_ref()?;
            let initial=values[*axis];
            let slope=&deltas[*axis];
            let (first,last)=accepted.intervals().find(|(first,last)|*first<=initial && initial<=*last)?;
            match slope.sign() {
                Plus=>limit=limit.min((last-initial)/slope+1u8),
                Minus=>limit=limit.min((initial-first)/(-slope)+1u8),
                _=>{}
            }
        }
        let change=if self.sum {
            (&differences[0].0+&differences[1].0,&differences[0].1+&differences[1].1)
        } else {
            let mut ranked=[(self.rank[0],&differences[0]),(self.rank[1],&differences[1])];
            ranked.sort_by_key(|(priority,_)|*priority);
            let mut decisive=None;
            for (priority,(offset,slope)) in ranked {
                if priority.is_none(){continue;}
                if offset.sign() != num_bigint::Sign::NoSign {
                    decisive=Some((offset.clone(),slope.clone()));break;
                }
                if slope.sign() != num_bigint::Sign::NoSign {return Some(1);}
            }
            decisive?
        };
        if change.0.sign() != Minus {return None;}
        if change.1.sign() == Plus {
            limit=limit.min((-change.0-1u8)/change.1+1u8);
        }
        u128::try_from(limit).ok()
    }
}

pub(super) fn binary_ordinary_prefix(
    body: &FunctionCallSites, target: PreparedCallable, source: &SourceIdentity,
    args: &[&BigInt], recipe: &BinaryRankedValue, work: &mut usize,
) -> Result<BinaryOrdinaryPrefix, ProjectCheck> {
    if recipe.target != target || args.len()!=2 || body.boundary.parameters.len()!=2
        || !body.checker_pure_calling_frame() || body.contextual_formal().is_some()
        || !body.structure.module_storage_uses.is_empty() || !body.callable_escapes.is_empty()
        || !body.assignments.is_empty() || !body.allocation_length_calls.is_empty()
        || !body.structure.checker_directives.is_empty()
        || body.structure.blocks.iter().any(|block| block.unsafe_context)
    { return Err(ProjectCheck::Unsupported); }
    let [result]=body.boundary.results.as_slice() else { return Err(ProjectCheck::Unsupported); };
    let ids=body.boundary.checker_parameter_bindings.as_deref().ok_or(ProjectCheck::Unsupported)?;
    if ids.len()!=2 || !is_integer_type(&result.ty) { return Err(ProjectCheck::Unsupported); }
    let mut tuple=args.iter().map(|value|(*value).clone()).collect::<Vec<_>>();
    if !tuple.iter().zip(&body.boundary.parameters).all(|(value,formal)|integer_literal_fits_type(value,&formal.ty))
    { return Err(ProjectCheck::Unsupported); }
    let structure=&body.structure;
    let parameter_types=body.boundary.parameters.iter().map(|formal| formal.ty.clone()).collect::<Vec<_>>();
    let at=|site:OccurrenceOrdinal| body.occurrences.get(site.0).map(|slot|
        wosy_syntax::SourceSpan::new(source.clone(),slot.span)).ok_or(ProjectCheck::Unsupported);
    let literal=|site:OccurrenceOrdinal| structure.prepared_range_literals.get(&site)
        .or_else(||structure.checker_integer_literals.get(&site));
    let mut steps=Vec::new();
    let mut pending=Vec::<BinaryTailPending>::new();
    let mut phases=Vec::<BinaryPrefixPhase>::new();
    let mut marks=[HashMap::<BigInt,usize>::new(),HashMap::new()];
    let mut seen=HashSet::new();
    let mut applicability=BinaryProofApplicability {args:None,suffix:None,returned_at:None, failed_step:None};
    let value='outer: loop {
        charge(work,tuple.len().saturating_add(1))?;
        let arguments=tuple.iter().collect::<Vec<_>>();
        if applicability.args.is_none() && recipe.admits(target,&arguments) {
            applicability.args=Some(tuple.clone());
            applicability.suffix=pending.last().map(|pending| pending.last_site().clone());
            if let Some(value)=&recipe.value {break value.clone();}
        }
        if !seen.insert(tuple.clone()) { return Err(ProjectCheck::Unsupported); }
        let pending_citation=applicability.failed_step.is_none() && !recipe.citations.is_empty();
        let possible_proof_domain=(applicability.args.is_none() || pending_citation).then_some(recipe.domain.as_slice());
        for moving in 0..2 {
            let fixed=1-moving;
            let Some(&begin)=marks[moving].get(&tuple[fixed]) else {continue;};
            let Some(first)=phases.get(begin) else {continue;};
            let delta=&tuple[moving]-&first.initial[moving];
            let cycle=&phases[begin..];
            if cycle.len() < 2 {continue;}
            let repeat=binary_prefix_cycle_count(&parameter_types,
                ids, structure, cycle, moving, &delta, possible_proof_domain, work)?;
            if repeat==0 {continue;}
            charge(work, steps.len().saturating_sub(first.event_start).saturating_add(cycle.len()))?;
            let recorded=Rc::new(steps[first.event_start..].to_vec());
            steps.push(failure_search::PathStep::RepeatedPureTailCycle { phases:recorded, depth:repeat });
            let last_call=cycle.last().ok_or(ProjectCheck::Unsupported)?.call.clone();
            let reverse_calls=Rc::new(cycle.iter().rev().map(|phase|(phase.call.clone(),phase.depth)).collect());
            pending.push(BinaryTailPending::Cycle{last_call,reverse_calls,depth:repeat});
            tuple[moving]+=delta*BigInt::from(repeat);
            phases.clear();
            marks.iter_mut().for_each(|map|map.clear());
            continue 'outer;
        }
        for moving in 0..2 {marks[moving].insert(tuple[1-moving].clone(),phases.len());}
        let frame_start = steps.len();
        let mut guard_route = Vec::new();
        let mut block=structure.root;
        loop {
            charge(work,1)?;
            let output=ranked_output_at(body,block,&result.ty).ok_or(ProjectCheck::Unsupported)?;
            if let Some(ConditionalRegion::Value { condition,then_block,else_block,.. })=body.conditionals.get(&output) {
                let guard=structure.checker_branches.get(condition).ok_or(ProjectCheck::Unsupported)?;
                let taken=match guard {
                    CheckerPredicate::Boolean(value)=>*value,
                    CheckerPredicate::Integer(guard)=>{
                        let slot=ids.iter().position(|binding|binding==&guard.binding).ok_or(ProjectCheck::Unsupported)?;
                        if body.boundary.parameters[slot].ty!=guard.ty { return Err(ProjectCheck::Unsupported); }
                        let relation=IntegerRelation::from_operator(&guard.operator).ok_or(ProjectCheck::Unsupported)?;
                        relation.accepts(tuple[slot].cmp(&guard.bound))
                    }
                    _=>return Err(ProjectCheck::Unsupported),
                };
                guard_route.push((*condition, taken));
                steps.push(failure_search::PathStep::Branch{condition:at(*condition)?,accepted:taken});
                block=if taken{*then_block}else{*else_block};
                continue;
            }
            if let Some(value)=literal(output) {
                if !integer_literal_fits_type(value,&result.ty) { return Err(ProjectCheck::Unsupported); }
                let returned_at=at(output)?;
                steps.push(failure_search::PathStep::Output(returned_at.clone()));
                applicability.returned_at=Some(returned_at);
                break 'outer value.clone();
            }
            let signature=body.checked_call_signatures.get(&output).ok_or(ProjectCheck::Unsupported)?;
            if structure.checker_direct_targets.get(&output)!=Some(&target)
                || !body.self_tail_candidates.contains(&output)
                || !signature.parameters.iter().eq(body.boundary.parameters.iter().map(|formal|&formal.ty))
                || !matches!(signature.outputs.outputs.as_slice(),[returned] if returned.ty==result.ty)
            { return Err(ProjectCheck::Unsupported); }
            let mut next=Vec::new();
            let mut translated = [false; 2];
            for (slot,ty) in signature.parameters.iter().enumerate() {
                charge(work,1)?;
                let OccurrenceNode::Expression(site)=structure.edges.get(&(
                    OccurrenceParent::Expression(output),OccurrenceEdge::CallArgument(slot),
                )).ok_or(ProjectCheck::Unsupported)? else { return Err(ProjectCheck::Unsupported); };
                let own_formal=|at|matches!(body.prepared_plain_name(at),
                    Some(PlainNameIdentity::Lexical(binding)) if binding==&ids[slot]);
                if structure.checked_types.expressions.get(site)!=Some(ty) { return Err(ProjectCheck::Unsupported); }
                let value=if let Some(value)=literal(*site) { value.clone() }
                    else if own_formal(*site) {translated[slot]=true; tuple[slot].clone()}
                    else {
                        let (left,op,right)=structure.prepared_range_binary.get(site)
                            .or_else(||structure.prepared_machine_integer_binary.get(site)).ok_or(ProjectCheck::Unsupported)?;
                        if !own_formal(*left) || [left,right].iter().any(|at| structure.checked_types.expressions.get(*at)!=Some(ty))
                        { return Err(ProjectCheck::Unsupported); }
                        let magnitude=literal(*right).ok_or(ProjectCheck::Unsupported)?;
                        translated[slot] = true;
                        match op { BinaryOperator::Add=>&tuple[slot]+magnitude,
                            BinaryOperator::Subtract=>&tuple[slot]-magnitude, _=>return Err(ProjectCheck::Unsupported) }
                    };
                if !integer_literal_fits_type(&value,ty) { return Err(ProjectCheck::Unsupported); }
                next.push(value);
            }
            let site=at(output)?;
            let mut authenticated_leaf = None;
            let pending_leaf = if pending_citation {
                if let Some(citation)=recipe.citations.get(&output) {
                    let invoked = pending.last().map(|frame| frame.last_site().clone());
                    applicability.failed_step = Some(citation.exact_failure(&parameter_types, &tuple, &recipe.domain,
                        invoked, &next).ok_or(ProjectCheck::Unsupported)?).flatten();
                    if applicability.failed_step.is_none() && recipe.admits(target,&arguments) {
                        authenticated_leaf=Some(citation);
                        false
                    } else { applicability.failed_step.is_none() }
                } else { false }
            } else { false };
            let deltas = [&next[0] - &tuple[0], &next[1] - &tuple[1]];
            let mut count = if translated.iter().zip(&deltas).all(|(known, delta)| *known || delta.bits() == 0)
                && !guard_route.is_empty()
            {
                binary_prefix_translation_count(&signature.parameters, ids, structure, &tuple, &deltas,
                    &guard_route, (applicability.args.is_none() || pending_leaf).then_some(recipe.domain.as_slice()), work)?
            } else { 1 };
            if let Some(citation)=authenticated_leaf {
                let scans=recipe.domain.iter().map(IntegerSet::interval_count).sum::<usize>()
                    .saturating_add(citation.preconditions.iter().filter_map(|show|show.accepted_lane.as_ref()
                        .map(|(_,accepted)|accepted.interval_count())).sum::<usize>());
                charge(work,scans.saturating_mul(2).saturating_add(12))?;
                count=citation.authenticated_run(&tuple,&recipe.domain,&deltas,&translated,count)
                    .ok_or(ProjectCheck::Unsupported)?;
            }
            if count > 1 {
                let depth = BigInt::from(count);
                for (axis, delta) in deltas.iter().enumerate() {
                    next[axis] = &tuple[axis] + delta * &depth;
                }
            }
            if count > 1 {
                let decisions = Rc::new(steps.split_off(frame_start));
                steps.push(failure_search::PathStep::RepeatedPureTail {
                    decisions, backedge: site.clone(), depth: count,
                });
            } else {
                steps.push(failure_search::PathStep::Call(site.clone()));
            }
            charge(work, 6)?;
            phases.push(BinaryPrefixPhase {
                initial: [tuple[0].clone(), tuple[1].clone()],
                last: [&next[0]-&deltas[0], &next[1]-&deltas[1]],
                after: [next[0].clone(), next[1].clone()],
                original_guards: guard_route, translated, event_start: frame_start,
                call: site.clone(), depth: count,
            });
            pending.push(BinaryTailPending::Edge(site, count));
            tuple=next;
            break;
        }
    };
    for tail in pending.into_iter().rev() {
        steps.push(match tail {
            BinaryTailPending::Edge(site, 1) => failure_search::PathStep::Return(site),
            BinaryTailPending::Edge(site, depth) => failure_search::PathStep::RepeatedPureTailReturns { backedge: site, depth },
            BinaryTailPending::Cycle {reverse_calls,depth,..} =>
                failure_search::PathStep::RepeatedPureTailCycleReturns {phases:reverse_calls,depth},
        });
    }
    Ok(BinaryOrdinaryPrefix{value,steps,applicability})
}

pub(super) fn verify<'a>(
    plan: &'a PlannedModuleProof<'_>, rank: &TypedInductionRank<'_>,
) -> Result<RankedInductionOutcome<'a>, ProjectCheck> {
    verify_impl(plan, rank, None, false, None)
}

pub(super) fn verify_binary_step_diagnostic<'a>(
    plan: &'a PlannedModuleProof<'_>, rank:&TypedInductionRank<'_>,
)->Result<RankedInductionOutcome<'a>,ProjectCheck> {
    verify_impl(plan,rank,None,rank.entries().len()==2&&rank.float_entry().is_none(), None)
}

pub(super) fn verify_reached_binary<'a>(
    plan: &'a PlannedModuleProof<'_>, rank: &TypedInductionRank<'_>,
    citations: &mut HashMap<OccurrenceOrdinal, BinaryCitationObligation>,
) -> Result<RankedInductionOutcome<'a>, ProjectCheck> {
    verify_impl(plan, rank, None, false, Some(citations))
}

fn verify_impl<'a>(
    plan: &'a PlannedModuleProof<'_>, rank: &TypedInductionRank<'_>,
    mut capture: Option<&mut Option<CappedTailRecipe>>,
    diagnose_binary_step: bool,
    mut capture_citations: Option<&mut HashMap<OccurrenceOrdinal, BinaryCitationObligation>>,
) -> Result<RankedInductionOutcome<'a>, ProjectCheck> {
    let typed = &plan.typed;
    let body = typed.body;
    let structure = &body.structure;
    if typed.input_names.len() != rank.entries().count() || body.call_occurrences.is_empty()
        || !body.assignments.is_empty() || !body.allocation_length_calls.is_empty()
        || !structure.checker_directives.is_empty() || !body.arms.is_empty()
        || structure.has_ordinary_contextual_places() || structure.checker_has_bool_contextual_declaration
    {
        return Err(ProjectCheck::Unsupported);
    }
    let (relation, bound) = match &typed.goal {
        TypedProofGoal::Literal { relation, bound, .. } | TypedProofGoal::Universal { relation, bound } => (relation, bound),
        _ => return Err(ProjectCheck::Unsupported),
    };
    let mut work = 0;
    let entry = if let Some((slot, _)) = rank.float_entry() {
        RankLane::Float(ranked_float::guarded_entry(plan, &slot.ty, &mut work)?)
    } else {
        let entry = Rectangle::entry(rank, plan.filter.as_deref().unwrap_or_default(), &mut work)?;
        for axis in &entry.0 { charge(&mut work, axis.interval_count())?; }
        RankLane::Integers(entry)
    };
    let mut pending = vec![(plan.steps.as_ref(), &plan.function.body, structure.root, entry.clone())];
    let mut matched_calls = 0;
    let mut has_base = false;
    let mut failure = None;
    let mut premise = InductionPremise::Unreachable;
    while let Some((proof, runtime, block, path)) = pending.pop() {
        charge(&mut work, 1)?;
        let output = ranked_output_at(body, block, typed.result_type).ok_or(ProjectCheck::Unsupported)?;
        if proof.items.len() != proof.terminated_items.len() { return Err(ProjectCheck::Unsupported); }
        let item = proof.items.first().ok_or(ProjectCheck::Unsupported)?;
        if let Some(ConditionalRegion::Value { condition, then_block, else_block, .. }) = body.conditionals.get(&output) {
            let branches = runtime.tail_conditional().ok_or(ProjectCheck::Unsupported)?;
            if body.occurrences.get(output.0).map(|node| node.span) != Some(branches.span) {
                return Err(ProjectCheck::Unsupported);
            }
            let (yes_proof, no_proof, proof_condition) = match item {
                ScalarBlockItem::Expression(ScalarExpression::If { condition, then_branch, else_branch, .. })
                    if proof.items.len() == 1 => (then_branch, else_branch, Some(condition.as_ref())),
                // An unbranched show is an obligation on every actual returning leaf.
                ScalarBlockItem::Expression(ScalarExpression::Call { receiver: Some(core), name, .. })
                    if core == "core" && name == "show" => (proof, proof, None),
                _ => return Err(ProjectCheck::Unsupported),
            };
            let (yes, no) = match path {
                RankLane::Integers(path) => {
                    let guard = structure.checker_branches.get(condition).ok_or(ProjectCheck::Unsupported)?;
                    if let Some(proof_condition) = proof_condition {
                        if &proof_input_condition::<true>(proof_condition, &typed.input_names, body, false)? != guard {
                            return Err(ProjectCheck::Unsupported);
                        }
                    }
                    let (yes, no) = path.split(rank, guard, &mut work)?;
                    (RankLane::Integers(yes), RankLane::Integers(no))
                }
                RankLane::Float(points) => {
                    let (axis, binding) = rank.float_entry().ok_or(ProjectCheck::Unsupported)?;
                    let guard = ranked_float::Guard::checked_runtime(body, *condition, branches.condition, &axis.ty, binding)
                        .ok_or(ProjectCheck::Unsupported)?;
                    if let Some(proof_condition) = proof_condition {
                        let authored = ranked_float::Guard::from_expression(proof_condition, &axis.ty, |expr|
                            matches!(expr, ScalarExpression::Name { name, .. } if name == &typed.input_names[axis.ordinal]))
                            .ok_or(ProjectCheck::Unsupported)?;
                        if authored != guard { return Err(ProjectCheck::Unsupported); }
                    }
                    let yes = points.keep(&guard, true, &mut work)?;
                    let no = points.keep(&guard, false, &mut work)?;
                    (RankLane::Float(yes), RankLane::Float(no))
                }
            };
            pending.push((no_proof, branches.else_branch, *else_block, no));
            pending.push((yes_proof, branches.then_branch, *then_block, yes));
        } else if let Some(value) = structure.checker_integer_literals.get(&output) {
            has_base = true;
            charge(&mut work, proof.items.len())?;
            let mut rejected = None;
            let mut rewritten = None;
            let mut literal_equality_shown = false;
            let equality = IntegerRelation::from_operator(&BinaryOperator::Equal).ok_or(ProjectCheck::Unsupported)?;
            for (item, &terminated) in proof.items.iter().zip(&proof.terminated_items) {
                if let Some((premise, context)) = rewrite::arguments(item) {
                    // A matcher visits only the two typed terms and the single
                    // hole in a bounded binary equality/comparison.
                    charge(&mut work, 6)?;
                    if !terminated { return Err(ProjectCheck::Unsupported); }
                    // A prior refutation is already the first failed step.
                    // It is not a premise and we must not derive past it.
                    if rejected.is_some() && path.reachable() { break; }
                    let TypedProofGoal::Literal { operator, bound, .. } = &typed.goal else {
                        return Err(ProjectCheck::Unsupported);
                    };
                    let goal = rewritten.get_or_insert_with(|| rewrite::Goal::new(operator, bound));
                    goal.apply(premise, context, &typed.output, typed.result_type, None, |premise| {
                        Ok(matches!(premise, rewrite::Premise::Literal(shown) if literal_equality_shown && shown == value))
                    })?;
                    continue;
                }
                let claim = IntegerComparison::from_expression(proof_show_expression(item, terminated)?)
                    .ok_or(ProjectCheck::Unsupported)?;
                let (_, relation, bound) = checked_literal_output_goal_borrowed(
                    claim, &typed.output, &typed.input_names, typed.result_type,
                )?;
                if relation.accepts(value.cmp(&bound)) {
                    literal_equality_shown |= relation == equality;
                } else if rejected.is_none() {
                    let ScalarBlockItem::Expression(show) = item else { return Err(ProjectCheck::Unsupported); };
                    rejected = Some(RankedBaseRejection::AuthoredShow(expression_span(show)));
                }
            }
            if failure.is_none() && path.reachable() {
                if rejected.is_none() {
                    let accepted = match rewritten {
                        Some(goal) => goal.accepts_literal_output(value)?,
                        None => relation.accepts(value.cmp(bound)),
                    };
                    if !accepted {
                        let goal = child(&child(plan.proof, SyntaxKind::ProofEnsures)?, SyntaxKind::Expression)?;
                        rejected = Some(RankedBaseRejection::Goal(wosy_syntax::byte_span(&goal)));
                    }
                }
                let Some(rejected) = rejected else { continue; };
                let entry = match path {
                    RankLane::Integers(path) => {
                        charge(&mut work, path.0.len())?;
                        let coordinates = path.0.iter().map(|axis| axis.extremes()
                            .map(|(first, _)| first.clone()).ok_or(ProjectCheck::Unsupported))
                            .collect::<Result<Vec<_>, _>>()?;
                        RankedBaseEntry::Integer(coordinates)
                    }
                    RankLane::Float(path) => RankedBaseEntry::Ieee(path.first(&mut work)?),
                };
                failure = Some(RankedBaseWitness {
                    proof_source: plan.proof_source, return_source: &typed.target.source,
                    entry, returned: value,
                    return_span: body.occurrences.get(output.0).ok_or(ProjectCheck::Unsupported)?.span, rejected,
                });
            }
        } else {
            charge(&mut work, proof.items.len())?;
            let (mut steps, mut terminations) = (proof.items.as_slice(), proof.terminated_items.as_slice());
            let (last, before) = steps.split_last().ok_or(ProjectCheck::Unsupported)?;
            let (&terminated, earlier) = terminations.split_last().ok_or(ProjectCheck::Unsupported)?;
            let rewrite = rewrite::arguments(last);
            if rewrite.is_some() {
                charge(&mut work, 6)?;
                if !terminated { return Err(ProjectCheck::Unsupported); }
                steps = before;
                terminations = earlier;
            }
            let (self_step, prefix) = steps.split_last().ok_or(ProjectCheck::Unsupported)?;
            let (&self_terminated, prefix_terminations) = terminations.split_last().ok_or(ProjectCheck::Unsupported)?;
            let mut preconditions = Vec::new();
            for (show, &terminated) in prefix.iter().zip(prefix_terminations) {
                let claim = proof_show_expression(show, terminated)?;
                if path.proves_entry_show(claim, typed, rank, &mut work)? { continue; }
                if !diagnose_binary_step && capture_citations.is_none() { return Err(ProjectCheck::Unsupported); }
                let RankLane::Integers(active)=&path else {return Err(ProjectCheck::Unsupported);};
                let [left,right]=active.0.as_slice() else {return Err(ProjectCheck::Unsupported);};
                let mut point=[left.extremes().ok_or(ProjectCheck::Unsupported)?.0.clone(),
                    right.extremes().ok_or(ProjectCheck::Unsupported)?.0.clone()];
                let lane=match proof_input_condition::<true>(claim,&typed.input_names,typed.body,false)? {
                    CheckerPredicate::Boolean(false)=>None,
                    CheckerPredicate::Integer(condition)=>{
                        let axis=rank.entries().position(|(slot,key)|slot.ty==condition.ty && *key==condition.binding)
                            .ok_or(ProjectCheck::Unsupported)?;
                        let relation=IntegerRelation::from_operator(&condition.operator).ok_or(ProjectCheck::Unsupported)?;
                        charge(&mut work,active.0[axis].interval_count())?;
                        let rejected=active.0[axis].keep_relation(relation.complement(),&condition.bound);
                        point[axis]=rejected.extremes().ok_or(ProjectCheck::Unsupported)?.0.clone();
                        Some((axis,IntegerSet::from_type(&condition.ty).ok_or(ProjectCheck::Unsupported)?
                            .keep_relation(relation,&condition.bound)))
                    }
                    _=>return Err(ProjectCheck::Unsupported),
                };
                let ScalarBlockItem::Expression(show)=show else {return Err(ProjectCheck::Unsupported);};
                let span=|range|wosy_syntax::SourceSpan::new(plan.proof_source.clone(),range);
                let authored=span(expression_span(show));
                if diagnose_binary_step {
                    use crate::{DiagnosticLabel,DiagnosticLabelKind,DiagnosticSeverity};
                    let [first,second]=typed.input_names.as_slice() else {return Err(ProjectCheck::Unsupported);};
                    return Ok(RankedInductionOutcome::StepRefuted(Diagnostic {
                        code:String::new(),severity:DiagnosticSeverity::Error,message:"proof obligation failed".to_owned(),
                        labels:vec![
                            DiagnosticLabel {kind:DiagnosticLabelKind::Primary,span:authored,
                                message:"the authored entry proposition is false at this step".to_owned()},
                            DiagnosticLabel {kind:DiagnosticLabelKind::Secondary,span:span(wosy_syntax::byte_span(plan.proof)),
                                message:"proof declaration".to_owned()},
                        ],notes:vec![format!("symbolic call entry: {first} = {}, {second} = {}",point[0],point[1])],
                    }));
                }
                preconditions.push(BinaryRankedEntryShow{span:authored,accepted_lane:lane});
            }
            let args = self_use(plan.name, self_step, self_terminated, typed, rank)?;
            let next = path.transition(&entry, rank, &args, &mut work)?;
            if diagnose_binary_step && matches!(next,InductionPremise::NotStrict|InductionPremise::CalleeWhereUnproved) {
                // A failing authored edge is not a candidate runtime
                // recurrence result. Show a point that actually fails
                // the step before asking whether the citation matches
                // the return expression used to close this proof.
                if let Some(diagnostic)=exact_binary_step_diagnostic(plan,rank,self_step,&path,&entry,&args,&next,&mut work)? {
                    return Ok(RankedInductionOutcome::StepRefuted(diagnostic));
                }
            }
            let actual = typed_tail_coordinates(plan,rank,output,runtime,args.len())?;
            let mut mismatch = args != actual;
            if mismatch && matches!((&path,args.len()),(RankLane::Integers(_),2)) {
                let point = binary_citation_identity(&path,&args,&actual,&mut work)?;
                mismatch = point.is_some();
                if diagnose_binary_step {
                    if let Some([first,second])=point {
                        let step_span=match self_step { ScalarBlockItem::Expression(expr)=>expression_span(expr),
                            _=>return Err(ProjectCheck::Unsupported) };
                        let [name0,name1]=typed.input_names.as_slice() else {return Err(ProjectCheck::Unsupported);};
                        let span=|range|wosy_syntax::SourceSpan::new(plan.proof_source.clone(),range);
                        use crate::{DiagnosticLabel, DiagnosticLabelKind, DiagnosticSeverity};
                        return Ok(RankedInductionOutcome::StepRefuted(Diagnostic {
                            code:String::new(), severity:DiagnosticSeverity::Error,
                            message:"proof obligation failed".to_owned(),labels:vec![
                                DiagnosticLabel {kind:DiagnosticLabelKind::Primary, span:span(step_span),
                                    message:"the cited call does not match the recursive call used by this proof step".to_owned()},
                                DiagnosticLabel {kind:DiagnosticLabelKind::Secondary, span:span(wosy_syntax::byte_span(plan.proof)),
                                    message:"proof declaration".to_owned()},
                            ], notes:vec![format!("symbolic call entry: {name0} = {first}, {name1} = {second}")],
                        }));
                    }
                }
            }
            if let Some(citations) = &mut capture_citations {
                if !path.reachable() {
                    matched_calls += 1;
                    continue;
                }
                if rewrite.is_some() && !preconditions.is_empty() { return Err(ProjectCheck::Unsupported); }
                if rewrite.is_none() && (!preconditions.is_empty() || mismatch || matches!(next, InductionPremise::NotStrict | InductionPremise::CalleeWhereUnproved)) {
                    let [first, second] = args.as_slice() else { return Err(ProjectCheck::Unsupported); };
                    let [first_priority, second_priority] = rank.priorities.as_slice() else { return Err(ProjectCheck::Unsupported); };
                    let operand = |arg: &Coordinate<'_>| -> Result<BinaryCitationOperand, ProjectCheck> {
                        Ok(match arg {
                            Coordinate::Entry => BinaryCitationOperand::Input,
                            Coordinate::Offset {add, magnitude} => BinaryCitationOperand::Offset(if *add { (*magnitude).clone() } else { -*magnitude }),
                            Coordinate::Literal(value) => BinaryCitationOperand::Literal(value.as_ref().clone()),
                            _ => return Err(ProjectCheck::Unsupported),
                        })
                    };
                    let ScalarBlockItem::Expression(step) = self_step else { return Err(ProjectCheck::Unsupported); };
                    let span = |range| wosy_syntax::SourceSpan::new(plan.proof_source.clone(), range);
                    if citations.insert(output, BinaryCitationObligation {
                        proof: span(wosy_syntax::byte_span(plan.proof)), citation: span(expression_span(step)), preconditions,
                        inputs: [operand(first)?, operand(second)?], rank: [*first_priority, *second_priority],
                        sum: rank.sum,
                    }).is_some() { return Err(ProjectCheck::Unsupported); }
                    matched_calls += 1;
                    continue;
                }
            }
            if mismatch { return Err(ProjectCheck::Unsupported); }
            matched_calls += 1;
            if let Some(capture) = &mut capture {
                let RankLane::Integers(entry) = &entry else { return Err(ProjectCheck::Unsupported); };
                if capture.is_some() { return Err(ProjectCheck::Unsupported); }
                charge(&mut work, args.len())?;
                for domain in &entry.0 { charge(&mut work, domain.interval_count())?; }
                let operations = args.iter().map(|op| Ok(match op {
                    Coordinate::Entry => IntegerTailOperand::Entry,
                    Coordinate::Offset { add, magnitude } => IntegerTailOperand::Offset(*add, (*magnitude).clone()),
                    Coordinate::Literal(v) => IntegerTailOperand::Literal(v.clone().into_owned()),
                    _ => return Err(ProjectCheck::Unsupported),
                })).collect::<Result<Vec<_>, _>>()?;
                **capture = Some(CappedTailRecipe { target: plan.target, site: output, operations, forwarder: None,
                    rank_axes: rank.axes().map(|(axis, _)| axis.ordinal).collect(), domains: entry.0.clone() });
            }
            if let Some((equation, context)) = rewrite {
                let TypedProofGoal::Literal { operator: operator @ BinaryOperator::Equal, bound, .. } = &typed.goal
                    else { return Err(ProjectCheck::Unsupported); };
                if !matches!(next, InductionPremise::Established) { return Err(ProjectCheck::Unsupported); }
                // This output is the exact authenticated smaller call's return.
                // Only its original induction equality is available here; no
                // actual value is produced, cached or reported by this step.
                let mut goal = rewrite::Goal::new(operator, bound);
                goal.apply(equation, context, &typed.output, typed.result_type, None, |premise| {
                    Ok(matches!(premise, rewrite::Premise::Literal(value) if value == bound))
                })?;
                if !goal.accepts_literal_output(bound)? { return Err(ProjectCheck::InvalidProof); }
            }
            match next {
                InductionPremise::Unreachable => {}
                next if matches!(premise, InductionPremise::Unreachable | InductionPremise::Established) => premise = next,
                _ => {}
            }
        }
    }
    // Every visited call occupies a distinct, direct final-output slot in the
    // prepared tree. No additional call in a condition or argument is covered.
    if !has_base || matched_calls != body.call_occurrences.len() { return Err(ProjectCheck::Unsupported); }
    Ok(if !entry.reachable() { RankedInductionOutcome::NoApplicable }
        else if let Some(base) = failure { RankedInductionOutcome::Refuted(base) }
        else { RankedInductionOutcome::Premise(premise) })
}

fn exact_binary_step_diagnostic(
    plan:&PlannedModuleProof<'_>, rank:&TypedInductionRank<'_>, step:&ScalarBlockItem,
    path:&RankLane, entry:&RankLane, arguments:&[Coordinate<'_>], reason:&InductionPremise, work:&mut usize,
)->Result<Option<Diagnostic>,ProjectCheck> {
    use crate::{DiagnosticLabel,DiagnosticLabelKind,DiagnosticSeverity};
    use wosy_syntax::SourceSpan;
    let (RankLane::Integers(path),RankLane::Integers(domain))=(path,entry) else {return Ok(None);};
    let [left,right]=path.0.as_slice() else {return Ok(None);};
    let (Some((ll,lh)),Some((rl,rh)))=(left.extremes(),right.extremes()) else {return Ok(None);};
    let step_span=match step {ScalarBlockItem::Expression(expression)=>expression_span(expression),_=>return Ok(None)};
    let predicate=match reason {
        InductionPremise::NotStrict=>"the cited step does not establish strict descent",
        InductionPremise::CalleeWhereUnproved=>"the cited arguments do not satisfy the proof's where condition",
        _=>return Ok(None),
    };
    let mut candidates = [(ll, rl), (ll, rh), (lh, rl), (lh, rh)]
        .map(|(left, right)| [left.clone(), right.clone()]).to_vec();
    if *reason == InductionPremise::CalleeWhereUnproved {
        // Global extrema can both enter the where domain while a
        // translated interval crosses an interior hole. Find a real
        // witness by pulling the first uncovered value back to its axis.
        for (axis, ((active, allowed), argument)) in path.0.iter()
            .zip(&domain.0).zip(arguments).enumerate()
        {
            let Coordinate::Offset { add, magnitude } = argument else { continue; };
            let offset = if *add { (*magnitude).clone() } else { -*magnitude };
            let probes = (usize::BITS - allowed.interval_count().leading_zeros()) as usize + 1;
            charge(work, active.interval_count().saturating_mul(probes))?;
            if let Some(outside) = active.intervals().find_map(|(lo, hi)|
                allowed.first_uncovered_in_interval(&(lo + &offset), &(hi + &offset)))
            {
                let mut point = [ll.clone(), rl.clone()];
                point[axis] = outside - offset;
                candidates.push(point);
            }
        }
    }
    for [l, r] in candidates {
        let point = Rectangle(vec![IntegerSet::singleton(&l), IntegerSet::singleton(&r)]);
        if transition(rank, domain, &point, arguments, work)? != *reason { continue; }
        let span = |range| SourceSpan::new(plan.proof_source.clone(), range);
        let [first, second] = plan.typed.input_names.as_slice() else { return Ok(None); };
        return Ok(Some(Diagnostic {
            code: String::new(), severity: DiagnosticSeverity::Error, message: "proof obligation failed".to_owned(),
            labels: vec![
                DiagnosticLabel { kind: DiagnosticLabelKind::Primary, span: span(step_span), message: predicate.to_owned() },
                DiagnosticLabel { kind: DiagnosticLabelKind::Secondary, span: span(wosy_syntax::byte_span(plan.proof)),
                    message: "proof declaration".to_owned() },
            ],
            notes: vec![format!("symbolic call entry: {first} = {l}, {second} = {r}")],
        }));
    }
    Ok(None)
}

#[cfg(test)]
pub(super) fn audit_premise(
    plan: &PlannedModuleProof<'_>, rank: &TypedInductionRank<'_>,
) -> Result<InductionPremise, ProjectCheck> {
    let [ScalarBlockItem::Expression(ScalarExpression::If { condition, else_branch, .. })] = plan.steps.items.as_slice()
        else { return Err(ProjectCheck::Unsupported); };
    let mut work = 0;
    let entry = Rectangle::entry(rank, plan.filter.as_deref().unwrap_or_default(), &mut work)?;
    let guard = proof_input_condition::<true>(condition, &plan.typed.input_names, plan.typed.body, false)?;
    let (_, recursive) = entry.clone().split(rank, &guard, &mut work)?;
    let ([item], [terminated]) = (else_branch.items.as_slice(), else_branch.terminated_items.as_slice())
        else { return Err(ProjectCheck::Unsupported); };
    let args = self_use(plan.name, item, *terminated, &plan.typed, rank)?;
    transition(rank, &entry, &recursive, &args, &mut work)
}
