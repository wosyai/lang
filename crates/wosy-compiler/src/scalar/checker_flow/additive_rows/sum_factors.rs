//! A complete region for each independent signed Unit-coefficient sum.
//!
//! Each fact keeps its original terms and exact set of permitted totals.
//! Intersecting unary domains cannot erase the relation between the remaining
//! terms. Domains and witness points are derived by interval addition, never
//! by enumerating a wide integer interval.
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in super::super) struct Fact {
    pub(in super::super) basis: Rc<Vec<(usize, bool)>>,
    domain: Rc<IntegerSet>,
}

pub(super) fn overlaps(row: &IntegerRow, form: &AdditiveForm) -> bool {
    row.additive_sum_facts.as_deref().is_some_and(|facts|
        facts.iter().any(|fact| fact.basis.iter().any(|(axis, _)| form.terms.contains_key(axis))))
}

fn compatible_basis(row: &IntegerRow, basis: &[(usize, bool)]) -> bool {
    !row.has_closed_radix() && row.entry.is_none()
        && basis.iter().all(|(axis, _)| *axis < row.additive_parameter_count && row.canonical_axis(*axis) == *axis
            && !row.order_mentions(*axis))
        && row.additive_sum_facts.as_deref().is_none_or(|facts| facts.iter().all(|fact|
            fact.basis.as_slice() == basis
                || !fact.basis.iter().any(|(axis, _)| basis.binary_search_by_key(axis, |&(axis, _)| axis).is_ok())))
}

fn add_domains(left: &IntegerSet, right: &IntegerSet, work: &mut usize) -> Option<IntegerSet> {
    charge_call_work(work, left.interval_count().saturating_add(right.interval_count()).saturating_add(1))?;
    if let Some(value) = right.singleton_value() {
        return Some(left.affine_unit(false, value, false));
    }
    if let Some(value) = left.singleton_value() {
        return Some(right.affine_unit(false, value, false));
    }
    let mut intervals = Vec::new();
    for (lo, hi) in left.intervals() {
        for (begin, end) in right.intervals() {
            charge_call_work(work, 1)?;
            intervals.push(IntegerSet::closed_interval(lo + begin, hi + end)?);
        }
    }
    let merge_log = usize::BITS - intervals.len().leading_zeros();
    charge_call_work(work, intervals.len().saturating_mul(merge_log as usize + 1))?;
    Some(IntegerSet::union(intervals.iter()))
}

fn components(row: &IntegerRow, basis: &[(usize, bool)], work: &mut usize) -> Option<Vec<IntegerSet>> {
    basis.iter().map(|&(axis, negated)| {
        let set = row.get(axis)?;
        charge_call_work(work, set.interval_count())?;
        Some(set.affine_unit(negated, &BigInt::default(), false))
    }).collect()
}

fn suffix(groups: &[IntegerSet], work: &mut usize) -> Option<Vec<IntegerSet>> {
    let mut parts = vec![IntegerSet::singleton(&BigInt::default())];
    for group in groups.iter().rev() {
        parts.push(add_domains(group, parts.last()?, work)?);
    }
    parts.reverse();
    Some(parts)
}

fn exact_intersection(a: &IntegerSet, b: &IntegerSet, work: &mut usize) -> Option<Option<IntegerSet>> {
    charge_call_work(work, a.interval_count().saturating_add(b.interval_count()))?;
    Some(match a.intersection(b) {
        IntegerIntersection::Empty => None,
        IntegerIntersection::Unchanged => Some(a.clone()),
        IntegerIntersection::Changed(selected) => Some(selected),
    })
}

fn compatible_shape(form: &AdditiveForm) -> Option<(Vec<(usize, bool)>, BigInt, bool)> {
    if form.terms.len() < 3 { return None; }
    let first = form.terms.first_key_value()?.1;
    let reflected = first.sign() == num_bigint::Sign::Minus;
    let scale = if reflected { -first } else { first.clone() };
    let basis = form.terms.iter().map(|(&axis, coefficient)| {
        let minus = coefficient.sign() == num_bigint::Sign::Minus;
        let magnitude = if minus { -coefficient } else { coefficient.clone() };
        (magnitude == scale).then_some((axis, minus ^ reflected))
    }).collect::<Option<Vec<_>>>()?;
    Some((basis, scale, reflected))
}

/// A new sum face or another cut of the same face. A different overlapping
/// form is left to the more general relation engine, never approximated.
pub(super) fn visit(
    row: &IntegerRow, form: &AdditiveForm, relation: IntegerRelation, selected: [bool;2],
    work: &mut usize, accept: &mut impl FnMut(Cow<'_, IntegerRow>, usize, &mut usize) -> Option<bool>,
) -> Option<Option<bool>> {
    let Some((basis, scale, reflected)) = compatible_shape(form) else { return Some(None); };
    if !compatible_basis(row, &basis) { return Some(None); }
    let mut relation = relation;
    let mut limit = -&form.constant;
    if reflected { relation = relation.reversed(); limit = -limit; }
    let (limit, relation) = super::scaled_cut(limit, &scale, relation)?;
    let existing = row.additive_sum_facts.as_deref().and_then(|facts|
        facts.iter().position(|fact| fact.basis.as_slice() == basis));
    let sums = if let Some(where_) = existing {
        row.additive_sum_facts.as_deref()?.get(where_)?.domain.as_ref().clone()
    } else {
        let values = components(row, &basis, work)?;
        suffix(&values, work)?.into_iter().next()?
    };
    let basis = Rc::new(basis);
    for (lane, enabled) in selected.into_iter().enumerate() {
        if !enabled { continue; }
        let kept = sums.keep_relation(if lane == 1 {relation} else {relation.complement()}, &limit);
        if kept.is_empty() { continue; }
        if kept == sums {
            if accept(Cow::Borrowed(row), lane, work)? { return Some(Some(true)); }
            continue;
        }
        charge_call_work(work, row.len())?;
        let mut piece = row.clone();
        let facts = Rc::make_mut(piece.additive_sum_facts.get_or_insert_with(Default::default));
        let fact = Fact { basis: Rc::clone(&basis), domain: Rc::new(kept) };
        if let Some(at) = existing { facts[at] = fact; } else { facts.push(fact); }
        if let Some(piece) = close(piece, work)? {
            if accept(Cow::Owned(piece), lane, work)? { return Some(Some(true)); }
        }
    }
    Some(Some(false))
}

/// Narrowing a single original term keeps the remaining joint region.
pub(super) fn close(mut row: IntegerRow, work: &mut usize) -> Option<Option<IntegerRow>> {
    let Some(facts) = row.additive_sum_facts.take() else { return Some(Some(row)); };
    let mut retained = Vec::with_capacity(facts.len());
    for fact in facts.iter() {
        if !compatible_basis(&row, &fact.basis) { return None; }
        let values = components(&row, &fact.basis, work)?;
        let rest = suffix(&values, work)?;
        let Some(sum) = exact_intersection(&fact.domain, rest.first()?, work)? else { return Some(None); };
        let mut prefix = IntegerSet::singleton(&BigInt::default());
        let zero = BigInt::default();
        for (n, (&(axis, negated), prior)) in fact.basis.iter().zip(&values).enumerate() {
            let others = add_domains(&prefix, rest.get(n+1)?, work)?;
            let missing = add_domains(&sum, &others.affine_unit(true, &zero, false), work)?;
            let Some(current) = exact_intersection(prior, &missing, work)? else { return Some(None); };
            let original = current.affine_unit(negated, &zero, false);
            if row.get(axis)?.as_ref() != &original {
                row.charge_affine_replacement(axis, original.interval_count(), work)?;
                row.replace_domain(axis, Rc::new(original));
            }
            prefix = add_domains(&prefix, prior, work)?;
        }
        retained.push(Fact { basis: Rc::clone(&fact.basis), domain: Rc::new(sum) });
    }
    row.additive_sum_facts = Some(Rc::new(retained));
    Some(Some(row))
}

pub(super) fn realize(mut row: IntegerRow, work: &mut usize) -> Option<Option<IntegerRow>> {
    let Some(current) = close(row, work)? else { return Some(None); };
    row = current;
    let Some(facts) = row.additive_sum_facts.take() else { return Some(Some(row)); };
    let zero = BigInt::default();
    for fact in facts.iter() {
        let values = components(&row, &fact.basis, work)?;
        let rest = suffix(&values, work)?;
        let mut total = fact.domain.extremes()?.0.clone();
        for (n, (&(axis, negated), original)) in fact.basis.iter().zip(&values).enumerate() {
            let shifted = rest.get(n+1)?.affine_unit(true, &total, false);
            let selected = exact_intersection(original, &shifted, work)??;
            let part = selected.extremes()?.0;
            total -= part;
            let source = if negated { -part } else { part.clone() };
            row.charge_affine_replacement(axis, 1, work)?;
            row.replace_domain(axis, Rc::new(IntegerSet::singleton(&source)));
        }
        if total != zero { return None; }
    }
    Some(Some(row))
}

fn canonical_fact(mut basis: Vec<(usize,bool)>, mut domain: IntegerSet) -> Option<Fact> {
    basis.sort_unstable_by_key(|&(axis,_)| axis);
    if basis.windows(2).any(|pair| pair[0].0 == pair[1].0) { return None; }
    if basis.first()?.1 {
        for (_, negative) in &mut basis { *negative = !*negative; }
        domain = domain.affine_unit(true,&BigInt::default(),false);
    }
    Some(Fact { basis:Rc::new(basis), domain:Rc::new(domain) })
}

fn attach(row: &mut IntegerRow, fact: Fact, work: &mut usize) -> Option<bool> {
    if !compatible_basis(row, &fact.basis) { return None; }
    charge_call_work(work, fact.basis.len().saturating_add(1))?;
    let facts = Rc::make_mut(row.additive_sum_facts.get_or_insert_with(Default::default));
    if let Some(previous) = facts.iter_mut().find(|prior| prior.basis == fact.basis) {
        let Some(domain) = exact_intersection(&previous.domain,&fact.domain,work)? else { return Some(false); };
        previous.domain = Rc::new(domain);
    } else {
        facts.push(fact);
    }
    Some(true)
}

pub(in super::super) fn project_to_formals(
    source: &IntegerRow, child: &mut IntegerRow, aliases: &HashMap<usize,usize>, work: &mut usize,
) -> Option<()> {
    let Some(facts) = &source.additive_sum_facts else { return Some(()); };
    child.additive_parameter_count = child.len();
    for fact in facts.iter() {
        let mut basis=Vec::new();
        for &(axis, sign) in fact.basis.iter() {
            if let Some(&formal) = aliases.get(&axis) {
                basis.push((child.canonical_axis(formal), sign));
            }
        }
        if basis.is_empty() { continue; }
        // Losing a column of a live sum takes existential projection and
        // reattachment to the original region. Never send its marginals
        // as if the child had an unrelated product of integer inputs.
        if basis.len() != fact.basis.len() { return None; }
        let relation = canonical_fact(basis, fact.domain.as_ref().clone())?;
        if !attach(child, relation, work)? { return None; }
    }
    let Some(projected)=close(child.clone(),work)? else { return None; };
    *child=projected;
    Some(())
}

pub(in super::super) fn merge_returned(
    mut target: IntegerRow, formals: &[CallableHistoryOperand<'_>],
    facts: Option<&[Fact]>, parameter_count: usize, work: &mut usize,
) -> Option<Option<IntegerRow>> {
    let Some(facts) = facts else { return close(target,work); };
    target.additive_parameter_count = parameter_count;
    for fact in facts {
        let mut basis=Vec::new();
        let mut constant=BigInt::default();
        for &(slot, negated) in fact.basis.iter() {
            match formals.get(slot)? {
                CallableHistoryOperand::Axis(_, axis) => basis.push((target.canonical_axis(*axis), negated)),
                CallableHistoryOperand::Exact((_, value)) => {
                    if negated { constant -= *value; } else { constant += *value; }
                }
            }
        }
        let domain=fact.domain.affine_unit(false,&-constant,false);
        if basis.is_empty() {
            if !domain.contains(&BigInt::default()) { return Some(None); }
            continue;
        }
        if basis.len() < 3 {
            // Literal substitutions in an exported fact are visible in
            // the compact formal cell; compact lower-arity transport is
            // handled by its existing unary/difference rules.
            return None;
        }
        if !attach(&mut target, canonical_fact(basis, domain)?, work)? { return Some(None); }
    }
    close(target,work)
}
