//! Exact (possibly disjoint) integer regions for primitive lexical ordering.
//!
//! Each stored edge is a closed difference or signed bound over current
//! lexical coordinates. A row keeps the joint region and unary ranges.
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

    // A unit affine view carries the original independent coordinate.
    // Its offset is exact authored-width symbolic arithmetic, not a
    // replacement of the two correlated domains by their marginals.
    fn order_coordinate(&self,axis:usize) -> (usize,bool,BigInt) {
        let axis=self.canonical_axis(axis);
        if let Some((class,map))=self.affine_class(axis).and_then(|class|
            class.member(axis).map(|map|(class,map)))
        {
            (class.anchor,map.reflected,map.offset.clone())
        } else { (axis,false,BigInt::default()) }
    }

    // The old region is closed, so removing the last name for a
    // value projects it out. If an equal old copy survives, retain both
    // incident edges under the promoted original coordinate.
    pub(super) fn rewrite_orders_for_overwrite(&mut self,axis:usize,replacement:Option<usize>) {
        let Some(facts)=&mut self.order_facts else {return;};
        if !facts.iter().any(|edge|edge.left==axis||edge.right==axis) {return;}
        let facts=Rc::make_mut(facts);
        if let Some(replacement)=replacement {
            for edge in facts {
                if edge.left==axis {edge.left=replacement;}
                if edge.right==axis {edge.right=replacement;}
            }
        } else {
            facts.retain(|edge|edge.left!=axis && edge.right!=axis);
            if facts.is_empty() {self.order_facts=None;}
        }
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
            .checked_mul(edges.len().saturating_add(1))?.checked_mul(3)?)?;
        let zero=BigInt::default();
        for (left,slot_left,delta_left) in axes {
            let (left,left_reflected,left_offset)=self.order_coordinate(*left);
            for (right,slot_right,delta_right) in axes {
                if slot_left==slot_right {continue;}
                let (right,right_reflected,right_offset)=self.order_coordinate(*right);
                // Aliases and known affine images of the same coordinate are
                // already projected as such by the receiving typed frame.
                if left==right {continue;}
                for (lf,rf) in [(false,false),(false,true),(true,false)] {
                    if lf!=rf && slot_left>slot_right {continue;}
                    let query=OrderArc::signed(left,lf^left_reflected,
                        right,rf^right_reflected,zero.clone());
                    let Some(bound)=edges.iter().find(|edge|edge.same_endpoints(&query))
                        else {continue;};
                    let dl=&left_offset+delta_left;
                    let dr=&right_offset+delta_right;
                    let dl=if lf {-dl} else {dl};
                    let dr=if rf {-dr} else {dr};
                    projected.push(OrderArc::signed(*slot_left,lf,*slot_right,rf,&bound.limit+dl-dr));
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
            let (left,left_reflected,left_offset)=self.order_coordinate(edge.left);
            let (right,right_reflected,right_offset)=self.order_coordinate(edge.right);
            let transformed=edge.substitute((left,left_reflected,&left_offset),
                (right,right_reflected,&right_offset));
            if transformed.left==transformed.right && !transformed.is_signed() {
                if transformed.limit<BigInt::default() {return Some(IntegerInputs::default());}
                continue;
            }
            axes.extend([transformed.left,transformed.right]);
            canonical.push(transformed);
        }
        if canonical.is_empty() {
            self.order_facts=None;
            return Some(IntegerInputs(vec![self]));
        }
        axes.sort_unstable();
        axes.dedup();
        let constraints=canonical.into_iter().map(|edge|
            Some(edge.remap(axes.binary_search(&edge.left).ok()?,axes.binary_search(&edge.right).ok()?))
        ).collect::<Option<Vec<_>>>()?;
        let intervals=axes.iter().map(|&axis| {
            let values=self.get(axis)?;
            charge_call_work(work,values.interval_count())?;
            Some(values.intervals().collect::<Vec<_>>())
        }).collect::<Option<Vec<_>>>()?;
        let Some(box_hulls)=intervals.iter().map(|segments| {
            Some((segments.first()?.0.clone(),segments.last()?.1.clone()))
        }).collect::<Option<Vec<_>>>() else {return Some(IntegerInputs::default());};
        let mut rows=Vec::new();
        // A disconnected unary domain represents a disjunction, but it
        // does not force a full Cartesian expansion. Close a hull first
        // and branch only on intervals that intersect the tightened hull.
        let mut pending=vec![box_hulls];
        while let Some(bounds)=pending.pop() {
            let Some(proof)=DifferenceBounds::close(&bounds,&constraints,work)? else {continue;};
            let hull=proof.hull();
            let mut split:Option<(usize,Vec<(BigInt,BigInt)>)>=None;
            let mut possible=true;
            for (dimension,((low,high),segments)) in hull.iter().zip(&intervals).enumerate() {
                charge_call_work(work,segments.len())?;
                let intersected=segments.iter().filter_map(|&(a,b)| {
                    let first=low.max(a);
                    let last=high.min(b);
                    (first<=last).then(||(first.clone(),last.clone()))
                }).collect::<Vec<_>>();
                if intersected.is_empty() {possible=false;break;}
                if intersected.len()==1 && &intersected[0].0==low && &intersected[0].1==high {continue;}
                if split.as_ref().is_none_or(|(_,from)|intersected.len()<from.len()) {
                    split=Some((dimension,intersected));
                }
            }
            if !possible {continue;}
            if let Some((axis,partitions))=split {
                charge_call_work(work,hull.len().checked_mul(partitions.len())?)?;
                for part in partitions.into_iter().rev() {
                    let mut child=hull.clone();
                    child[axis]=part;
                    pending.push(child);
                }
                continue;
            }
            charge_call_work(work,self.len().saturating_add(axes.len()))?;
            let mut projected=self.clone();
            for (&axis,(low,high)) in axes.iter().zip(hull) {
                projected.replace_domain(axis,Rc::new(IntegerSet::closed_interval(low,high)?));
            }
            let zero=BigInt::default();
            let kept=axes.iter().copied().enumerate()
                .map(|(dimension,axis)|(dimension,axis,&zero)).collect::<Vec<_>>();
            let retained=proof.project(&kept,work)?;
            projected.order_facts=(!retained.is_empty()).then(||Rc::new(retained));
            rows.push(projected);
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
