//! Exact feasibility for finite integer unions and difference constraints.
//! The solver visits interval cells, never individual values.
use super::*;

#[derive(Clone)]
pub(super) struct DifferenceCut {
    /// `to - from <= limit`.
    pub(super) from: usize,
    pub(super) to: usize,
    pub(super) limit: BigInt,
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

pub(super) fn feasible_point(
    domain: &[Rc<IntegerSet>], cuts: &[DifferenceCut], work: &mut usize,
) -> Option<Option<Vec<BigInt>>> {
    let intervals: Vec<Vec<_>> = domain.iter().map(|d| d.intervals().collect()).collect();
    if intervals.iter().any(Vec::is_empty) { return Some(None); }
    let mut cursor = vec![0; intervals.len()];
    let mut cell = Vec::with_capacity(intervals.len());
    loop {
        cell.extend(intervals.iter().zip(&cursor).map(|(axis, i)|axis[*i]));
        if let Some(witness) = point_with_bounds(cuts,&cell,work)? { return Some(Some(witness)); }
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
    let c = |from,to,limit:i64| DifferenceCut {from,to,limit:limit.into()};
    assert_eq!(feasible_point(&domain,&[c(0,1,0),c(1,0,0)],&mut 0),Some(None));
    let point=feasible_point(&domain,&[c(1,0,3),c(0,1,-3)],&mut 0).flatten().unwrap();
    assert_eq!(point[0].clone()-&point[1],3.into());
    let cyclic = [c(0,1,-1),c(1,0,0)];
    assert_eq!(feasible_point(&domain,&cyclic,&mut 0),Some(None));
}
