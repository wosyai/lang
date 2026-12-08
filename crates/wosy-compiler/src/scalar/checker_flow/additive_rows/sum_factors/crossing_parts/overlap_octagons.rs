use super::*;
use std::collections::{BTreeMap,HashMap};

/// Form exact mathematical groups with identical occurrences in the selected
/// facts. Each group stores signed original inputs, not materialized locals.
pub(in super::super) struct Overlap {
    groups:Vec<Vec<(usize,bool)>>,
    faces:Vec<Vec<(usize,bool)>>,
}

impl Overlap {
    pub(super) fn new(bases:&[&[(usize,bool)]])->Option<Self> {
        let mut axes=BTreeMap::<usize,Vec<(usize,bool)>>::new();
        for (face,basis) in bases.iter().enumerate() {
            for &(axis,reflected) in *basis { axes.entry(axis).or_default().push((face,reflected)); }
        }
        let mut by_pattern=HashMap::<Vec<(usize,bool)>,usize>::new();
        let mut groups=Vec::<Vec<(usize,bool)>>::new();
        let mut faces=vec![Vec::new();bases.len()];
        for (axis,signs) in axes {
            let canonical=signs.first()?.1;
            let shape=signs.iter().map(|&(face,sign)|(face,sign^canonical)).collect::<Vec<_>>();
            let group=if let Some(&group)=by_pattern.get(&shape) {group} else {
                let group=groups.len();
                for &(face,relative) in &shape {
                    let terms=faces.get_mut(face)?;
                    if terms.len()>=2 {return None;}
                    terms.push((group,relative));
                }
                by_pattern.insert(shape,group);
                groups.push(Vec::new());
                group
            };
            groups[group].push((axis,canonical));
        }
        Some(Self{groups,faces})
    }

    fn visit(
        &self,row:&IntegerRow,facts:&[&Fact],work:&mut usize,
        mut witness:impl FnMut(&difference_bounds::DifferenceBounds,&mut usize)->Option<bool>,
    )->Option<()> {
        let group_domains=self.groups.iter().map(|basis|group_sum(row,basis,work)).collect::<Option<Vec<_>>>()?;
        let count=self.groups.len();
        let domains=group_domains.iter().chain(facts.iter().map(|fact|fact.domain.as_ref()))
            .map(|set|set.intervals().collect::<Vec<_>>()).collect::<Vec<_>>();
        let mut selected=vec![0usize;domains.len()];
        loop {
            charge_call_work(work,domains.len())?;
            let values=domains.iter().zip(&selected).map(|(set,&at)|set.get(at).copied())
                .collect::<Option<Vec<_>>>()?;
            let mut box_domains=values.get(..count)?.iter().map(|(lo,hi)|((*lo).clone(),(*hi).clone())).collect::<Vec<_>>();
            let mut arcs=Vec::new();
            let mut feasible=true;
            for (terms,&(low,high)) in self.faces.iter().zip(values.get(count..)?) {
                match terms.as_slice() {
                    &[(group,negated)]=>{
                        let (lower,upper)=if negated {(-high,-low)} else {(low.clone(),high.clone())};
                        let (from,to)=box_domains.get_mut(group)?;
                        *from=from.clone().max(lower);
                        *to=to.clone().min(upper);
                        if *from>*to {feasible=false;break;}
                    },
                    &[(a,neg_a),(b,neg_b)]=>{
                        arcs.push(difference_bounds::Arc::signed(a,neg_a,b,!neg_b,high.clone()));
                        arcs.push(difference_bounds::Arc::signed(b,!neg_b,a,neg_a,-low));
                    },
                    _=>return None,
                };
            }
            if feasible {
                if let Some(proof)=difference_bounds::DifferenceBounds::close(&box_domains,&arcs,work)? {
                    if witness(&proof,work)? {return Some(());}
                }
            }
            let mut advanced=false;
            for i in (0..selected.len()).rev() {
                selected[i]+=1;
                if selected[i]<domains[i].len() {advanced=true;break;}
                selected[i]=0;
            }
            if !advanced {return Some(());}
        }
    }

    fn projected_domains(&self,row:&IntegerRow,facts:&[&Fact],work:&mut usize)->Option<Option<Vec<IntegerSet>>> {
        let mut projected=vec![Vec::<IntegerSet>::new();self.groups.len()];
        let mut found=false;
        self.visit(row,facts,work,|proof,work| {
            let hull=proof.hull();
            if hull.len()!=projected.len() {return None;}
            charge_call_work(work,hull.len())?;
            for (destination,(low,high)) in projected.iter_mut().zip(hull) {
                destination.push(IntegerSet::closed_interval(low,high)?);
            }
            found=true;
            Some(false)
        })?;
        if !found {return Some(None);}
        Some(Some(projected.iter().map(|ranges|IntegerSet::union(ranges.iter())).collect()))
    }

    pub(super) fn project(&self,row:&mut IntegerRow,facts:&[&Fact],work:&mut usize)->Option<bool> {
        let Some(projected)=self.projected_domains(row,facts,work)? else {return Some(false);};
        for (basis,range) in self.groups.iter().zip(projected) {
            charge_call_work(work,range.interval_count())?;
            project_group(row,basis,&range,work)?;
        }
        Some(true)
    }

    pub(super) fn project_complete_groups(
        &self,row:&IntegerRow,facts:&[&Fact],aliases:&HashMap<usize,usize>,work:&mut usize,
    )->Option<Option<Vec<Fact>>> {
        let seen=|basis:&[(usize,bool)]| basis.iter().any(|(axis,_)|aliases.contains_key(axis));
        let complete=|basis:&[(usize,bool)]| basis.iter().all(|(axis,_)|aliases.contains_key(axis));
        if self.groups.iter().any(|basis|seen(basis)&&!complete(basis)) {return Some(None);}
        let zero=BigInt::default();
        let selected=self.groups.iter().enumerate().filter(|(_,basis)|complete(basis))
            .map(|(slot,_)|(slot,slot,&zero)).collect::<Vec<_>>();
        if selected.len()<2 {return Some(None);}
        let mut result=None;
        let mut incompatible=false;
        self.visit(row,facts,work,|proof,work| {
            let hull=proof.hull();
            let mut projected=Vec::new();
            for &(index,_,_) in &selected {
                let (low,high)=hull.get(index)?.clone();
                projected.push(canonical_fact(self.groups.get(index)?.clone(),IntegerSet::closed_interval(low,high)?)?);
            }
            for relation in proof.project(&selected,work)? {
                let [(a,neg_a),(b,neg_b)]=relation.sum_terms();
                let mut terms=Vec::new();
                let mut min=BigInt::default();
                for (group,negative) in [(a,neg_a),(b,neg_b)] {
                    let basis=self.groups.get(group)?;
                    charge_call_work(work,basis.len().saturating_add(1))?;
                    terms.extend(basis.iter().map(|&(axis,sign)|(axis,sign^negative)));
                    let (lo,hi)=hull.get(group)?;
                    min+=if negative {-hi} else {lo.clone()};
                }
                projected.push(canonical_fact(terms,IntegerSet::closed_interval(min,relation.limit)?)?);
            }
            if result.as_ref().is_some_and(|previous|previous!=&projected) {
                // One row stores one closed region, never the union's hull.
                incompatible=true;
                return Some(true);
            }
            result=Some(projected);
            Some(false)
        })?;
        Some(if incompatible {None} else {result})
    }

    pub(super) fn partial_group(
        &self,row:&IntegerRow,facts:&[&Fact],aliases:&HashMap<usize,usize>,work:&mut usize,
    )->Option<(Vec<(usize,bool)>,IntegerSet)> {
        let mut selected=self.groups.iter().enumerate().filter(|(_,basis)|
            basis.iter().any(|(axis,_)|aliases.contains_key(axis)));
        let (group,basis)=selected.next()?;
        if selected.next().is_some() {return None;}
        let domains=self.projected_domains(row,facts,work)??;
        Some((basis.clone(),domains.into_iter().nth(group)?))
    }

    pub(super) fn witness(&self,row:&mut IntegerRow,facts:&[&Fact],work:&mut usize)->Option<()> {
        let mut found=None;
        self.visit(row,facts,work,|proof,work| {
            found=Some(proof.sample(0,work)?);
            Some(true)
        })?;
        let sample=found?;
        if sample.len()!=self.groups.len() {return None;}
        for (basis,total) in self.groups.iter().zip(sample) {
            witness_group(row,basis,total,work)?;
        }
        Some(())
    }
}
