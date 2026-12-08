//! Integer-tight signed order over a finite typed box.
//!
//! Node 2*a denotes x[a], and node 2*a+1 denotes -x[a].
//! The shortest-path matrix is coherent with the signed mirror of each
//! authored inequality. Tightening adjacent signed copies is necessary:
//! real-valued closure alone would accept e.g. x+y=1 and x=y.
use super::{charge_call_work, BigInt};

pub(super) struct TightSignedOrder {
    bounds: Vec<Vec<BigInt>>,
}

impl TightSignedOrder {
    fn twice_floor(value:&BigInt)->BigInt {
        // BigInt's signed right shift is floor division by positive powers of 2.
        (value >> 1u8) << 1u8
    }

    pub(super) fn close(
        axes:&[(BigInt,BigInt)],
        constraints:impl IntoIterator<Item=(usize,usize,BigInt)>,
        work:&mut usize,
    )->Option<Option<Self>> {
        let zero=BigInt::default();
        let count=axes.len().checked_mul(2)?;
        let square=count.checked_mul(count)?;
        charge_call_work(work,square.checked_mul(count.checked_add(4)?)?)?;
        let unary=axes.iter().flat_map(|(lo,hi)|[
            (lo.clone(),hi.clone()),(-hi,-lo),
        ]).collect::<Vec<_>>();
        let mut bounds=unary.iter().enumerate().map(|(from,(_,hi))|{
            unary.iter().enumerate().map(|(to,(lo,_))|
                if from==to {zero.clone()} else {hi-lo}).collect::<Vec<_>>()
        }).collect::<Vec<_>>();
        for (left,right,limit) in constraints {
            charge_call_work(work,1)?;
            if left>=count || right>=count {return None;}
            if limit<bounds[left][right] {bounds[left][right]=limit.clone();}
            if limit<bounds[right^1][left^1] {bounds[right^1][left^1]=limit;}
        }
        for via in 0..count {
            for from in 0..count {
                for to in 0..count {
                    let via_limit=&bounds[from][via]+&bounds[via][to];
                    if via_limit<bounds[from][to] {bounds[from][to]=via_limit;}
                }
                if bounds[from][from]<zero {return Some(None);}
            }
        }
        let unary=bounds.iter().enumerate().map(|(from,limits)|
            Self::twice_floor(&limits[from^1]) >> 1u8).collect::<Vec<_>>();
        for from in 0..count {
            if &unary[from]+&unary[from^1]<zero {return Some(None);}
        }
        for from in 0..count {
            for to in 0..count {
                // The integer-tight closure of a consistent, closed,
                // coherent octagon; floor each unary half before addition.
                let through_zero=&unary[from]+&unary[to^1];
                if through_zero<bounds[from][to] {bounds[from][to]=through_zero;}
            }
        }
        Some(Some(Self{bounds}))
    }

    pub(super) fn upper(&self,left:usize,right:usize)->Option<&BigInt> {
        self.bounds.get(left)?.get(right)
    }

    pub(super) fn hull(&self)->Vec<(BigInt,BigInt)> {
        (0..self.bounds.len()/2).map(|axis| {
            let node=axis*2;
            (-(&self.bounds[node^1][node]>>1u8),&self.bounds[node][node^1]>>1u8)
        }).collect()
    }

    pub(super) fn sample(&self,pivot:usize,work:&mut usize)->Option<Vec<BigInt>> {
        let mut hull=self.hull();
        let count=hull.len();
        if pivot>count {return None;}
        let count_signed=count.checked_mul(2)?;
        let mut fixed=Vec::new();
        for step in 0..count {
            // Choose a witnessed extremum from the exact currently
            // projected integer domain, then cut that dimension only.
            let axis=(step+pivot)%count;
            let point=if step==0 && pivot<count {hull[axis].1.clone()}
                else {hull[axis].0.clone()};
            fixed.push((axis,point.clone()));
            hull[axis]=(point.clone(),point);
            if step+1<count {
                let arcs=(0..count_signed).flat_map(|left| (0..count_signed).filter_map(move |right|
                    (left!=right).then(||(left,right,self.bounds[left][right].clone()))));
                hull=Self::close(&hull,arcs,work)??.hull();
            }
        }
        fixed.sort_unstable_by_key(|(axis,_)|*axis);
        Some(fixed.into_iter().map(|(_,point)|point).collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn half_integral_cycle_is_not_an_integer_witness() {
        let constraints=[(0,3,1.into()),(3,0,(-1).into()),(0,2,0.into()),(2,0,0.into())];
        let axes=vec![((-3).into(),3.into());2];
        assert!(TightSignedOrder::close(&axes,constraints,&mut 0).unwrap().is_none());
    }

    #[test]
    fn integer_tight_order_projects_exact_extrema_and_samples() {
        use std::iter::once;
        let negate=|node:usize,values:&[i32;3]| if node%2==0 {values[node/2]} else {-values[node/2]};
        let axes=vec![((-3).into(),3.into());3];
        for shift in -4..=4 {
            for difference in -4..=4 {
                let constraints=[(0,3,shift),(3,0,-shift),(2,4,difference),(4,2,-difference),(4,1,shift+1)];
                let feasible=(-3..=3).flat_map(|x|(-3..=3).flat_map(move |y|
                    (-3..=3).map(move |z|[x,y,z]))).filter(|values|
                    constraints.iter().all(|&(l,r,k)|negate(l,values)-negate(r,values)<=k))
                    .collect::<Vec<_>>();
                let mut work=0;
                let proof=TightSignedOrder::close(&axes,constraints.map(|(l,r,k)|(l,r,k.into())),&mut work).unwrap();
                if feasible.is_empty() { assert!(proof.is_none()); continue; }
                let proof=proof.unwrap();
                for left in 0..6 {
                    for right in 0..6 {
                        let expected=feasible.iter().map(|actual|negate(left,actual)-negate(right,actual)).max().unwrap();
                        assert_eq!(proof.upper(left,right),Some(&expected.into()));
                    }
                }
                for pivot in (0..3).chain(once(3)) {
                    let sampled=proof.sample(pivot,&mut work).unwrap();
                    assert!(feasible.iter().any(|row|row.iter().map(|&n|BigInt::from(n)).eq(sampled.iter().cloned())));
                }
            }
        }
    }
}
