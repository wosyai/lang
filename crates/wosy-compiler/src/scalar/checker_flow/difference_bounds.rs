//! Exact finite feasibility for integer differences within one typed box.
use super::{charge_call_work, BigInt, IntegerRelation};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Arc {
    pub(super) left: usize,
    pub(super) right: usize,
    // x[left] - x[right] <= limit; strict integer order uses -1.
    pub(super) limit: BigInt,
}

pub(super) struct DifferenceBounds {
    greatest: Vec<Vec<BigInt>>,
    constant: usize,
}

impl DifferenceBounds {
    pub(super) fn close(
        axes: &[(BigInt, BigInt)], constraints: &[Arc], work: &mut usize,
    ) -> Option<Option<Self>> {
        let constant = axes.len();
        let count = constant.checked_add(1)?;
        let square = count.checked_mul(count)?;
        charge_call_work(work, square.checked_add(square.checked_mul(count)?)?
            .checked_add(constraints.len())?)?;
        let zero = BigInt::default();
        let lower = axes.iter().map(|(lo, _)| lo).chain(std::iter::once(&zero)).collect::<Vec<_>>();
        let upper = axes.iter().map(|(_, hi)| hi).chain(std::iter::once(&zero)).collect::<Vec<_>>();
        let mut greatest = upper.iter().enumerate().map(|(i, hi)|
            lower.iter().enumerate().map(|(j, lo)| if i == j { zero.clone() } else { *hi - *lo })
                .collect::<Vec<_>>()).collect::<Vec<_>>();
        for arc in constraints {
            if arc.left >= constant || arc.right >= constant { return None; }
            let slot = greatest.get_mut(arc.left)?.get_mut(arc.right)?;
            if arc.limit < *slot { slot.clone_from(&arc.limit); }
        }
        for via in 0..count {
            for from in 0..count {
                for to in 0..count {
                    let path = &greatest[from][via] + &greatest[via][to];
                    if path < greatest[from][to] { greatest[from][to] = path; }
                }
                if greatest[from][from] < zero { return Some(None); }
            }
        }
        Some(Some(Self { greatest, constant }))
    }

    pub(super) fn hull(&self) -> Vec<(BigInt, BigInt)> {
        (0..self.constant).map(|axis| (-&self.greatest[self.constant][axis], self.greatest[axis][self.constant].clone())).collect()
    }

    pub(super) fn difference(&self, first: usize, second: usize) -> Option<(BigInt, BigInt)> {
        if first >= self.constant || second >= self.constant { return None; }
        Some((-self.greatest.get(second)?.get(first)?.clone(), self.greatest.get(first)?.get(second)?.clone()))
    }

    // Normalize one shortest-path potential vector to the fixed zero
    // coordinate. It obeys every original interval and every order edge,
    // and attains the upper differences relative to this chosen pivot.
    pub(super) fn sample(&self, pivot: usize) -> Option<Vec<BigInt>> {
        let zero = self.greatest.get(self.constant)?.get(pivot)?;
        (0..self.constant).map(|axis| Some(self.greatest.get(axis)?.get(pivot)? - zero)).collect()
    }
}

// Interpret an authored comparison over two already-authenticated integer
// coordinates without enumerating values. BigInt offsets are proof arithmetic;
// checked source operations have already established their typed domain.
pub(super) fn comparison_alternatives(
    left:usize,right:usize,offset:&BigInt,relation:IntegerRelation,
) -> Vec<Vec<Arc>> {
    use std::cmp::Ordering::{Less,Equal,Greater};
    let forward=|strict:bool| Arc {left,right,limit:if strict {offset-1u8} else {offset.clone()}};
    let reverse=|strict:bool| Arc {left:right,right:left,limit:if strict {-offset-1u8} else {-offset}};
    match [relation.accepts(Less),relation.accepts(Equal),relation.accepts(Greater)] {
        [false,false,false]=>Vec::new(),
        [true,false,false]=>vec![vec![forward(true)]],
        [true,true,false]=>vec![vec![forward(false)]],
        [false,false,true]=>vec![vec![reverse(true)]],
        [false,true,true]=>vec![vec![reverse(false)]],
        [false,true,false]=>vec![vec![forward(false),reverse(false)]],
        [true,false,true]=>vec![vec![forward(true)],vec![reverse(true)]],
        [true,true,true]=>vec![Vec::new()],
    }
}

impl DifferenceBounds {
    // Existential projection of a closed integer difference system keeps
    // the closed submatrix for retained coordinates. Translations of these
    // original values apply to recorded edges, not merely their marginal bounds.
    pub(super) fn project(&self, source:&[(usize,usize,&BigInt)],
        work:&mut usize,
    ) -> Option<Vec<Arc>> {
        charge_call_work(work,source.len().checked_mul(source.len())?)?;
        let hull=self.hull();
        let mut relations=Vec::new();
        for &(source_left,left,left_offset) in source {
            for &(source_right,right,right_offset) in source {
                if left==right {continue;}
                let (_,upper)=self.difference(source_left,source_right)?;
                // A bound entailed by independently projected unary ranges
                // need not occupy storage in the returned constraint graph.
                if upper < &hull.get(source_left)?.1 - &hull.get(source_right)?.0 {
                    relations.push(Arc {left,right,limit:upper+left_offset-right_offset});
                }
            }
        }
        Some(relations)
    }
}
