use super::*;

struct SharedCut {
    left: Vec<(usize, bool)>,
    shared: Vec<(usize, bool)>,
    right: Vec<(usize, bool)>,
    reflect_shared: bool,
}

impl SharedCut {
    fn new(left: &[(usize,bool)], right: &[(usize,bool)]) -> Option<Self> {
        let mut divided = Self { left:Vec::new(), shared:Vec::new(), right:Vec::new(), reflect_shared:false };
        let mut reflection=None;
        for &(axis,negative) in left {
            if let Ok(index)=right.binary_search_by_key(&axis,|&(slot,_)|slot) {
                let sign=negative ^ right[index].1;
                if reflection.is_some_and(|prior| prior!=sign) { return None; }
                reflection=Some(sign);
                divided.shared.push((axis,negative));
            } else {
                divided.left.push((axis,negative));
            }
        }
        for &(axis,negative) in right {
            if left.binary_search_by_key(&axis,|&(slot,_)|slot).is_err() { divided.right.push((axis,negative)); }
        }
        if divided.left.is_empty() || divided.right.is_empty() { return None; }
        divided.reflect_shared=reflection?;
        Some(divided)
    }

    fn solve(&self,row:&IntegerRow,left:&IntegerSet,right:&IntegerSet,work:&mut usize)
        -> Option<Option<CrossingSolution>>
    {
        let a=group_sum(row,&self.left,work)?;
        let shared=group_sum(row,&self.shared,work)?;
        let b=group_sum(row,&self.right,work)?;
        let feasible_left=minus(left,&a,work)?;
        let feasible_right=minus(right,&b,work)?.affine_unit(self.reflect_shared, &BigInt::default(),false);
        let Some(shared)=exact_intersection(&shared,&feasible_left,work)? else {return Some(None);};
        let Some(shared)=exact_intersection(&shared,&feasible_right,work)? else {return Some(None);};
        let reflected=shared.affine_unit(self.reflect_shared,&BigInt::default(),false);
        let Some(a_projected)=exact_intersection(&a,&minus(left,&shared,work)?,work)? else {return Some(None);};
        let Some(b_projected)=exact_intersection(&b,&minus(right,&reflected,work)?,work)? else {return Some(None);};
        let Some(left_total)=exact_intersection(left,&add_domains(&a,&shared,work)?,work)? else {return Some(None);};
        let Some(right_total)=exact_intersection(right,&add_domains(&b,&reflected,work)?,work)? else {return Some(None);};
        Some(Some(CrossingSolution{a:a_projected,b:b_projected,shared,left_total,right_total}))
    }
}

struct CrossingSolution {
    a: IntegerSet,
    b: IntegerSet,
    shared: IntegerSet,
    left_total: IntegerSet,
    right_total: IntegerSet,
}

fn group_sum(row:&IntegerRow,axes:&[(usize,bool)],work:&mut usize)->Option<IntegerSet> {
    suffix(&components(row,axes,work)?,work)?.into_iter().next()
}
fn minus(left:&IntegerSet,right:&IntegerSet,work:&mut usize)->Option<IntegerSet> {
    add_domains(left,&right.affine_unit(true,&BigInt::default(),false),work)
}

fn project_group(
    row:&mut IntegerRow, axes:&[(usize,bool)], group:&IntegerSet, work:&mut usize,
)->Option<()> {
    let original=components(row,axes,work)?;
    let suffix=suffix(&original,work)?;
    let zero=BigInt::default();
    let mut before=IntegerSet::singleton(&zero);
    for (index,(&(axis,reflected), input)) in axes.iter().zip(&original).enumerate() {
        let others=add_domains(&before,suffix.get(index+1)?,work)?;
        let selected=exact_intersection(input,&minus(group,&others,work)?,work)??;
        let selected=selected.affine_unit(reflected,&zero,false);
        if row.get(axis)?.as_ref()!=&selected {
            row.charge_affine_replacement(axis,selected.interval_count(),work)?;
            row.replace_domain(axis,Rc::new(selected));
        }
        before=add_domains(&before,input,work)?;
    }
    Some(())
}

fn witness_group(
    row:&mut IntegerRow, axes:&[(usize,bool)], mut total:BigInt,work:&mut usize,
)->Option<()> {
    let components=components(row,axes,work)?;
    let suffix=suffix(&components,work)?;
    for (index,(&(axis,reflected),input)) in axes.iter().zip(&components).enumerate() {
        let window=suffix.get(index+1)?.affine_unit(true,&total,false);
        let selected=exact_intersection(input,&window,work)??;
        let point=selected.extremes()?.0;
        total-=point;
        let point=if reflected {-point} else {point.clone()};
        row.charge_affine_replacement(axis,1,work)?;
        row.replace_domain(axis,Rc::new(IntegerSet::singleton(&point)));
    }
    (total==BigInt::default()).then_some(())
}

fn intersects(a:&[(usize,bool)],b:&[(usize,bool)])->bool {
    a.iter().any(|&(axis,_)| b.binary_search_by_key(&axis,|&(index,_)|index).is_ok())
}

pub(super) fn is_crossing(left:&[(usize,bool)],right:&[(usize,bool)])->bool {
    intersects(left,right)
        && nested_orientation(left,right).is_none()
        && nested_orientation(right,left).is_none()
}

pub(super) fn accepts_basis(facts:&[Fact], basis:&[(usize,bool)])->bool {
    let entering=facts.iter().map(|fact|fact.basis.as_slice()).collect::<Vec<_>>();
    if entering.contains(&basis) {return true;}
    let crossing=entering.iter().copied().find(|candidate|is_crossing(candidate,basis));
    let Some(other)=crossing else {
        // An existing crossing pair cannot acquire a third attached face.
        return entering.iter().copied().filter(|candidate|intersects(candidate,basis)).all(|candidate|
            !entering.iter().copied().any(|side|is_crossing(candidate,side)));
    };
    SharedCut::new(other,basis).is_some() &&
        entering.iter().copied().all(|item| item==other || (!intersects(item,basis) && !intersects(item,other)))
}

pub(super) struct CrossingPair {
    left:usize,
    right:usize,
    cut:SharedCut,
}

pub(super) fn separate(facts:&[Fact],work:&mut usize)->Option<(Vec<usize>,Vec<CrossingPair>)> {
    let mut used=vec![false;facts.len()];
    let mut crossing=Vec::new();
    for (i,left) in facts.iter().enumerate() {
        if used[i] {continue;}
        for (j,right) in facts.iter().enumerate().skip(i+1) {
            charge_call_work(work,left.basis.len()+1)?;
            if !is_crossing(&left.basis,&right.basis) {continue;}
            if used[j] {return None;}
            let cut=SharedCut::new(&left.basis,&right.basis)?;
            for (k,third) in facts.iter().enumerate() {
                if i==k || j==k {continue;}
                charge_call_work(work,third.basis.len()+1)?;
                if intersects(&left.basis,&third.basis) || intersects(&right.basis,&third.basis) {return None;}
            }
            used[i]=true;
            used[j]=true;
            crossing.push(CrossingPair{left:i,right:j,cut});
            break;
        }
    }
    Some((used.into_iter().enumerate().filter_map(|(i,paired)|(!paired).then_some(i)).collect(),crossing))
}

impl CrossingPair {
    pub(super) fn project(&self,row:&mut IntegerRow,facts:&mut [Fact],work:&mut usize)->Option<bool> {
        let Some(solution)=self.cut.solve(row,&facts[self.left].domain,&facts[self.right].domain,work)? else {return Some(false);};
        project_group(row,&self.cut.left,&solution.a,work)?;
        project_group(row,&self.cut.shared,&solution.shared,work)?;
        project_group(row,&self.cut.right,&solution.b,work)?;
        facts[self.left].domain=Rc::new(solution.left_total);
        facts[self.right].domain=Rc::new(solution.right_total);
        Some(true)
    }

    pub(super) fn witness(&self,row:&mut IntegerRow,facts:&[Fact],work:&mut usize)->Option<()> {
        let left=&facts[self.left].domain;
        let right=&facts[self.right].domain;
        let solution=self.cut.solve(row,left,right,work)??;
        let shared=solution.shared.extremes()?.0.clone();
        let sign=if self.cut.reflect_shared {-&shared} else {shared.clone()};
        let shifted_left=left.affine_unit(false,&-&shared,false);
        let shifted_right=right.affine_unit(false,&-sign,false);
        let a=exact_intersection(&solution.a,&shifted_left,work)??.extremes()?.0.clone();
        let b=exact_intersection(&solution.b,&shifted_right,work)??.extremes()?.0.clone();
        witness_group(row,&self.cut.left,a,work)?;
        witness_group(row,&self.cut.right,b,work)?;
        witness_group(row,&self.cut.shared,shared,work)
    }
}
