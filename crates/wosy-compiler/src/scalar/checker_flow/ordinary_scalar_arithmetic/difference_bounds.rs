//! Exact finite feasibility for integer differences within one typed box.
use super::{charge_call_work, BigInt};

#[derive(Clone, Copy)]
pub(super) struct Arc {
    pub(super) left: usize,
    pub(super) right: usize,
    // x[left] - x[right] <= limit; strict integer order uses -1.
    pub(super) limit: i8,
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
            let limit = BigInt::from(arc.limit);
            if limit < *slot { *slot = limit; }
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
