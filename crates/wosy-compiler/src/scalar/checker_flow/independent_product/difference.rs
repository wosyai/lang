//! Exact feasibility for finite integer unions and difference constraints.
//! The solver visits interval cells, never individual values.
use super::*;

#[derive(Clone)]
pub(super) struct DifferenceCut {
    /// `sign(to) * to - sign(from) * from <= limit`.
    pub(super) from: usize,
    pub(super) to: usize,
    pub(super) limit: BigInt,
    pub(super) from_positive: bool,
    pub(super) to_positive: bool,
}

fn point_with_bounds(
    cuts: &[DifferenceCut], intervals: &[(&BigInt, &BigInt)], work: &mut usize,
) -> Option<Option<Vec<BigInt>>> {
    let origin = intervals.len();
    let mut potential = vec![BigInt::default(); origin + 1];
    for pass in 0..=origin {
        charge_call_work(work, cuts.len().saturating_add(origin.saturating_mul(2)))?;
        let mut changed = false;
        let mut tighten = |from: usize, to: usize, limit: &BigInt| {
            let next = potential.get(from)? + limit;
            if next < *potential.get(to)? {
                potential[to] = next;
                changed = true;
            }
            Some(())
        };
        for cut in cuts {
            tighten(cut.from, cut.to, &cut.limit)?;
        }
        for (axis, &(lo, hi)) in intervals.iter().enumerate() {
            tighten(origin, axis, hi)?;
            tighten(axis, origin, &-lo)?;
        }
        if !changed {
            let zero = potential.pop()?;
            for value in &mut potential { *value -= &zero; }
            return Some(Some(potential));
        }
        if pass == origin { return Some(None); }
    }
    unreachable!("the finite vertex relaxation either converges or detects a negative cycle")
}

type Term = (usize, bool);
type Rows = HashMap<Vec<Term>, BigInt>;

/// Elimination is exact over integers: each eliminated coefficient is ±1,
/// so a remaining assignment is extendible iff every integer lower bound is
/// at most every integer upper bound. A resulting ±2 on a single coordinate
/// is rounded downward before that coordinate can itself be eliminated.
fn signed_point(
    cuts: &[DifferenceCut], intervals: &[(&BigInt, &BigInt)], work: &mut usize,
) -> Option<Option<Vec<BigInt>>> {
    fn insert(rows: &mut Rows, mut terms: Vec<Term>, mut limit: BigInt) -> Option<bool> {
        terms.sort_unstable();
        if let [left,right]=terms.as_slice() {
            if left.0==right.0 {
                if left.1==right.1 {
                    terms.pop();
                    limit >>= 1usize;
                } else { terms.clear(); }
            }
        }
        if terms.is_empty() {return Some(limit >= BigInt::default());}
        rows.entry(terms).and_modify(|previous| {
            if limit < *previous { *previous=limit.clone(); }
        }).or_insert(limit);
        Some(true)
    }

    let mut rows=Rows::new();
    for cut in cuts {
        if !insert(&mut rows,vec![(cut.from,!cut.from_positive),(cut.to,cut.to_positive)],cut.limit.clone())? {
            return Some(None);
        }
    }
    for (axis,&(lo,hi)) in intervals.iter().enumerate() {
        insert(&mut rows,vec![(axis,true)],hi.clone())?;
        insert(&mut rows,vec![(axis,false)],-lo)?;
    }
    type Bound = (Option<Term>,BigInt);
    let mut history:Vec<(Vec<Bound>,Vec<Bound>)>=Vec::with_capacity(intervals.len());
    for axis in 0..intervals.len() {
        let mut positive=Vec::new();
        let mut negative=Vec::new();
        let mut remainder=Rows::new();
        for (terms,limit) in rows {
            if let Some((_,sign))=terms.iter().find(|(i,_)|*i==axis) {
                let residual=terms.iter().copied().find(|(i,_)|*i!=axis);
                if *sign {positive.push((residual,limit));}
                else {negative.push((residual,limit));}
            } else {remainder.insert(terms,limit);}
        }
        charge_call_work(work,positive.len().saturating_mul(negative.len()))?;
        for (p,b) in &positive {
            for (n,c) in &negative {
                if !insert(&mut remainder,p.iter().chain(n).copied().collect(),b+c)? {
                    return Some(None);
                }
            }
        }
        history.push((positive,negative));
        rows=remainder;
    }
    let mut witness=vec![BigInt::default();intervals.len()];
    for (axis,(positive,negative)) in history.into_iter().enumerate().rev() {
        let eval=|terms:Option<Term>| match terms {
            Some((i,true))=>witness[i].clone(),
            Some((i,false))=>-&witness[i],
            None=>BigInt::default(),
        };
        let upper=positive.into_iter().map(|(term,limit)|limit-eval(term)).min()?;
        let lower=negative.into_iter().map(|(term,limit)|eval(term)-limit).max()?;
        if upper<lower{return None;}
        witness[axis]=lower;
    }
    Some(Some(witness))
}

pub(super) fn feasible_point(
    domain: &[Rc<IntegerSet>], cuts: &[DifferenceCut], work: &mut usize,
) -> Option<Option<Vec<BigInt>>> {
    if cuts.is_empty() {
        return Some(domain.iter().map(|values| values.extremes().map(|(first,_)|first.clone())).collect());
    }
    let intervals: Vec<Vec<_>> = domain.iter().map(|d| d.intervals().collect()).collect();
    if intervals.iter().any(Vec::is_empty) { return Some(None); }
    let mut cursor = vec![0; intervals.len()];
    let mut cell = Vec::with_capacity(intervals.len());
    loop {
        cell.extend(intervals.iter().zip(&cursor).map(|(axis, i)|axis[*i]));
        let point = if cuts.iter().all(|c| c.from_positive && c.to_positive) {
            point_with_bounds(cuts,&cell,work)?
        } else { signed_point(cuts,&cell,work)? };
        if point.is_some() {return Some(point);}
        cell.clear();
        let Some(axis) = (0..cursor.len()).rev().find(|&j| cursor[j] + 1 < intervals[j].len()) else {
            return Some(None);
        };
        cursor[axis] += 1;
        cursor[axis+1..].fill(0);
    }
}

#[test]
fn difference_paths_preserve_cycles_and_discrete_interval_gaps() {
    let i = |lo:i64,hi:i64| IntegerSet::closed_interval(lo.into(),hi.into()).unwrap();
    let sparse = Rc::new(IntegerSet::union([&i(0,0),&i(7,10)]));
    let fixed = Rc::new(i(4,5));
    let domain = [sparse,fixed];
    let c = |from,to,limit:i64| DifferenceCut {from,to,limit:limit.into(),from_positive:true,to_positive:true};
    assert_eq!(feasible_point(&domain,&[c(0,1,0),c(1,0,0)],&mut 0),Some(None));
    let point=feasible_point(&domain,&[c(1,0,3),c(0,1,-3)],&mut 0).flatten().unwrap();
    assert_eq!(point[0].clone()-&point[1],3.into());
    let cyclic = [c(0,1,-1),c(1,0,0)];
    assert_eq!(feasible_point(&domain,&cyclic,&mut 0),Some(None));
}


#[test]
fn signed_paths_round_integer_halves_and_produce_an_exact_point() {
    let d = Rc::new(IntegerSet::closed_interval((-100).into(),100.into()).unwrap());
    let domain = [Rc::clone(&d),d];
    let sum = |positive:bool,limit:i64| DifferenceCut {from:1,to:0,limit:limit.into(),from_positive:!positive,to_positive:positive};
    let equality = [
        DifferenceCut {from:0,to:1,limit:0.into(),from_positive:true,to_positive:true},
        DifferenceCut {from:1,to:0,limit:0.into(),from_positive:true,to_positive:true},
    ];
    let odd = [equality[0].clone(),equality[1].clone(),sum(true,3),sum(false,-3)];
    assert_eq!(feasible_point(&domain,&odd,&mut 0),Some(None));
    let even = [equality[0].clone(),equality[1].clone(),sum(true,4),sum(false,-4)];
    assert_eq!(feasible_point(&domain,&even,&mut 0),Some(Some(vec![2.into(),2.into()])));
}
