//! Exact (possibly disjoint) integer regions for primitive lexical ordering.
//!
//! Each stored edge is a closed difference bound over current lexical
//! coordinates. A row keeps the joint region as well as exact unary ranges.
use super::*;
use super::difference_bounds::{Arc as OrderArc, DifferenceBounds};

impl IntegerRow {
    pub(super) fn symbolic_order(&self) -> bool {
        self.order_facts.is_some()
    }

    pub(super) fn order_mentions(&self,axis:usize) -> bool {
        let axis=self.canonical_axis(axis);
        self.joint_orders().iter().any(|edge| edge.left==axis || edge.right==axis)
    }

    pub(super) fn joint_orders(&self) -> &[OrderArc] {
        self.order_facts.as_deref().map_or(&[],Vec::as_slice)
    }

    pub(super) fn formal_orders(&self, arity:usize, work:&mut usize) -> Option<Vec<OrderArc>> {
        if !self.symbolic_order() {return Some(Vec::new());}
        let axes=(0..arity).map(|axis|(axis,axis,BigInt::default())).collect::<Vec<_>>();
        self.project_orders(&axes,work)
    }

    // The bounds were transitively closed before storage. Restricting them
    // to a set of surviving coordinates is existential projection, not a
    // loss of a relation that formerly ran through a hidden lexical value.
    pub(super) fn project_orders(
        &self, axes:&[(usize,usize,BigInt)], work:&mut usize,
    ) -> Option<Vec<OrderArc>> {
        let edges=self.joint_orders();
        let mut projected=Vec::new();
        charge_call_work(work,axes.len().checked_mul(axes.len())?
            .checked_mul(edges.len().saturating_add(1))?)?;
        for (left,slot_left,delta_left) in axes {
            let left=self.canonical_axis(*left);
            for (right,slot_right,delta_right) in axes {
                if slot_left==slot_right {continue;}
                let right=self.canonical_axis(*right);
                if let Some(bound)=edges.iter().find(|edge|edge.left==left && edge.right==right) {
                    projected.push(OrderArc {
                        left:*slot_left,right:*slot_right,limit:&bound.limit+delta_left-delta_right,
                    });
                }
            }
        }
        Some(projected)
    }

    pub(super) fn normalize_orders(
        mut self, additional:&[OrderArc], work:&mut usize,
    ) -> Option<IntegerInputs> {
        if additional.is_empty() && self.order_facts.is_none() {
            return Some(IntegerInputs(vec![self]));
        }
        let mut canonical=Vec::with_capacity(self.joint_orders().len()+additional.len());
        let mut axes=Vec::new();
        charge_call_work(work,self.joint_orders().len().checked_add(additional.len())?)?;
        for edge in self.joint_orders().iter().chain(additional) {
            let left=self.canonical_axis(edge.left);
            let right=self.canonical_axis(edge.right);
            if left==right {
                if edge.limit<BigInt::default() {return Some(IntegerInputs::default());}
                continue;
            }
            if self.affine_touches(left) || self.affine_touches(right) {
                // A separately modeled affine class is not an independent
                // coordinate of this difference system.
                return None;
            }
            axes.extend([left,right]);
            canonical.push(OrderArc {left,right,limit:edge.limit.clone()});
        }
        if canonical.is_empty() {
            self.order_facts=None;
            return Some(IntegerInputs(vec![self]));
        }
        axes.sort_unstable();
        axes.dedup();
        let constraints=canonical.into_iter().map(|edge|Some(OrderArc {
            left:axes.binary_search(&edge.left).ok()?,
            right:axes.binary_search(&edge.right).ok()?,
            limit:edge.limit,
        })).collect::<Option<Vec<_>>>()?;
        let intervals=axes.iter().map(|&axis| {
            let values=self.get(axis)?;
            charge_call_work(work,values.interval_count())?;
            Some(values.intervals().collect::<Vec<_>>())
        }).collect::<Option<Vec<_>>>()?;
        if intervals.iter().any(Vec::is_empty) {return Some(IntegerInputs::default());}
        let mut rows=Vec::new();
        let mut cursor=vec![0;axes.len()];
        loop {
            let domain=intervals.iter().zip(&cursor).map(|(bounds,&index)| {
                let &(low,high)=bounds.get(index)?;
                Some((low.clone(),high.clone()))
            }).collect::<Option<Vec<_>>>()?;
            if let Some(proof)=DifferenceBounds::close(&domain,&constraints,work)? {
                charge_call_work(work,self.len().saturating_add(axes.len()))?;
                let mut projected=self.clone();
                for (&axis,(low,high)) in axes.iter().zip(proof.hull()) {
                    projected.replace_domain(axis,Rc::new(IntegerSet::closed_interval(low,high)?));
                }
                let zero=BigInt::default();
                let kept=axes.iter().copied().enumerate()
                    .map(|(dimension,axis)|(dimension,axis,&zero)).collect::<Vec<_>>();
                let retained=proof.project(&kept,work)?;
                projected.order_facts=(!retained.is_empty()).then(||Rc::new(retained));
                rows.push(projected);
            }
            let Some(index)=cursor.iter().enumerate().rfind(|&(index,offset)| *offset+1<intervals[index].len())
                .map(|(index,_)|index) else {break;};
            cursor[index]+=1;
            cursor[index+1..].fill(0);
        }
        Some(IntegerInputs(rows))
    }
}

pub(super) fn visit_lexical_difference(
    row:&IntegerRow, axes:[usize;2], relation:IntegerRelation, selected:[bool;2],
    work:&mut usize, accept:&mut impl FnMut(Cow<'_,IntegerRow>,usize,&mut usize)->Option<bool>,
) -> Option<bool> {
    let zero=BigInt::default();
    for (lane,enabled) in selected.into_iter().enumerate() {
        if !enabled {continue;}
        let relation=if lane==1 {relation} else {relation.complement()};
        for alternative in super::difference_bounds::comparison_alternatives(axes[0],axes[1],&zero,relation) {
            for retained in row.clone().normalize_orders(&alternative,work)?.0 {
                if accept(Cow::Owned(retained),lane,work)? {return Some(true);}
            }
        }
    }
    Some(false)
}
