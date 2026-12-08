//! Exact finite feasibility for integer differences within one typed box.
use super::{charge_call_work, BigInt, IntegerRelation};
use super::signed_order::TightSignedOrder;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::scalar) struct Arc {
    pub(super) left: usize,
    pub(super) right: usize,
    // Signed endpoints, e.g. x[left] - (-x[right]); strict order uses -1.
    left_reflected:bool,
    right_reflected:bool,
    pub(super) limit: BigInt,
}

impl Arc {
    pub(super) fn difference(left:usize,right:usize,limit:BigInt)->Self {
        Self {left,right,left_reflected:false,right_reflected:false,limit}
    }

    pub(super) fn signed(left:usize,left_reflected:bool,right:usize,right_reflected:bool,limit:BigInt)->Self {
        if left_reflected && right_reflected {return Self::difference(right,left,limit);}
        if left_reflected!=right_reflected && left>right {
            // A sum is commutative; use one coherent orientation.
            return Self{left:right,right:left,left_reflected,right_reflected,limit};
        }
        Self {left,right,left_reflected,right_reflected,limit}
    }

    pub(super) fn is_signed(&self)->bool {self.left_reflected||self.right_reflected}

    pub(super) fn sum_terms(&self)->[(usize,bool);2] {
        [(self.left,self.left_reflected),(self.right,!self.right_reflected)]
    }
    pub(super) fn same_endpoints(&self,other:&Self)->bool {
        self.left==other.left && self.right==other.right
            && self.left_reflected==other.left_reflected && self.right_reflected==other.right_reflected
    }

    pub(super) fn remap(&self,left:usize,right:usize)->Self {
        Self::signed(left,self.left_reflected,right,self.right_reflected,self.limit.clone())
    }

    fn nodes(&self)->Option<(usize,usize)> {
        Some((self.left.checked_mul(2)?.checked_add(usize::from(self.left_reflected))?,
              self.right.checked_mul(2)?.checked_add(usize::from(self.right_reflected))?))
    }

    // Express the current two operands as affine functions of another pair.
    // A reflection changes the coefficient's sign, not the chosen history.
    pub(super) fn substitute(&self,(left,lf,lo):(usize,bool,&BigInt),
        (right,rf,ro):(usize,bool,&BigInt))->Self {
        let left_offset=if self.left_reflected {-lo} else {lo.clone()};
        let right_offset=if self.right_reflected {-ro} else {ro.clone()};
        Self::signed(left,self.left_reflected^lf,right,self.right_reflected^rf,
            &self.limit-left_offset+right_offset)
    }

    pub(in crate::scalar) fn holds(&self,values:&[&BigInt])->bool {
        let left=values[self.left];
        let right=values[self.right];
        let lhs=if self.left_reflected {-left} else {left.clone()};
        let rhs=if self.right_reflected {-right} else {right.clone()};
        lhs-rhs<=self.limit
    }
}

pub(in crate::scalar) struct DifferenceBounds {
    greatest: Vec<Vec<BigInt>>,
    constant: usize,
    signed:Option<TightSignedOrder>,
}

impl DifferenceBounds {
    pub(in crate::scalar) fn close(
        axes: &[(BigInt, BigInt)], constraints: &[Arc], work: &mut usize,
    ) -> Option<Option<Self>> {
        let constant = axes.len();
        if constraints.iter().any(Arc::is_signed) {
            let signed=constraints.iter().map(|arc| {
                let (left,right)=arc.nodes()?;
                Some((left,right,arc.limit.clone()))
            }).collect::<Option<Vec<_>>>()?;
            let Some(signed)=TightSignedOrder::close(axes,signed,work)? else {return Some(None);};
            return Some(Some(Self {greatest:Vec::new(),constant,signed:Some(signed)}));
        }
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
        Some(Some(Self { greatest, constant, signed:None }))
    }

    pub(in crate::scalar) fn hull(&self) -> Vec<(BigInt, BigInt)> {
        if let Some(signed)=&self.signed {return signed.hull();}
        (0..self.constant).map(|axis| (-&self.greatest[self.constant][axis], self.greatest[axis][self.constant].clone())).collect()
    }

    pub(super) fn difference(&self, first: usize, second: usize) -> Option<(BigInt, BigInt)> {
        if first >= self.constant || second >= self.constant { return None; }
        if let Some(signed)=&self.signed {
            return Some((-signed.upper(second*2,first*2)?.clone(),signed.upper(first*2,second*2)?.clone()));
        }
        Some((-self.greatest.get(second)?.get(first)?.clone(), self.greatest.get(first)?.get(second)?.clone()))
    }

    pub(super) fn sum(&self,first:usize,second:usize)->Option<(BigInt,BigInt)> {
        let signed=self.signed.as_ref()?;
        Some((-signed.upper(first*2+1,second*2)?.clone(),signed.upper(first*2,second*2+1)?.clone()))
    }

    // Normalize one shortest-path potential vector to the fixed zero
    // coordinate. It obeys every original interval and every order edge,
    // and attains the upper differences relative to this chosen pivot.
    pub(super) fn sample(&self,pivot:usize,work:&mut usize)->Option<Vec<BigInt>> {
        if let Some(signed)=&self.signed {return signed.sample(pivot,work);}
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
    signed_comparison_alternatives(left,false,right,false,offset,relation)
}

pub(in crate::scalar) fn signed_comparison_alternatives(
    left:usize,lf:bool,right:usize,rf:bool,offset:&BigInt,relation:IntegerRelation,
)->Vec<Vec<Arc>> {
    use std::cmp::Ordering::{Less,Equal,Greater};
    let forward=|strict:bool| Arc::signed(left,lf,right,rf,if strict {offset-1u8} else {offset.clone()});
    let reverse=|strict:bool| Arc::signed(right,rf,left,lf,if strict {-offset-1u8} else {-offset});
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
        if let Some(signed)=&self.signed {
            charge_call_work(work,source.len().checked_mul(source.len())?.checked_mul(3)?)?;
            for &(source_left,left,left_offset) in source {
                for &(source_right,right,right_offset) in source {
                    if left==right {continue;}
                    for (lf,rf) in [(false,false),(false,true),(true,false)] {
                        // Each signed sum needs just its one coherent orientation.
                        if lf!=rf && left>right {continue;}
                        let upper=signed.upper(source_left*2+usize::from(lf),source_right*2+usize::from(rf))?;
                        let a=hull.get(source_left)?;
                        let b=hull.get(source_right)?;
                        let individual_upper=if lf {-&a.0} else {a.1.clone()};
                        let individual_lower=if rf {-&b.1} else {b.0.clone()};
                        if upper<&(individual_upper-individual_lower) {
                            let dl=if lf {-left_offset} else {left_offset.clone()};
                            let dr=if rf {-right_offset} else {right_offset.clone()};
                            relations.push(Arc::signed(left,lf,right,rf,upper+dl-dr));
                        }
                    }
                }
            }
            return Some(relations);
        }
        for &(source_left,left,left_offset) in source {
            for &(source_right,right,right_offset) in source {
                if left==right {continue;}
                let (_,upper)=self.difference(source_left,source_right)?;
                // A bound entailed by independently projected unary ranges
                // need not occupy storage in the returned constraint graph.
                if upper < &hull.get(source_left)?.1 - &hull.get(source_right)?.0 {
                    relations.push(Arc::difference(left,right,upper+left_offset-right_offset));
                }
            }
        }
        Some(relations)
    }
}
