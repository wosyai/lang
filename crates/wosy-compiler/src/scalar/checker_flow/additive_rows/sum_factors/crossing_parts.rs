use super::*;
mod overlap_octagons;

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

fn component(
    bases:&[&[(usize,bool)]], start:usize, visited:&mut [bool], work:&mut usize,
)->Option<Vec<usize>> {
    let mut selected=vec![start];
    *visited.get_mut(start)?=true;
    let mut index=0;
    while let Some(&i)=selected.get(index) {
        index+=1;
        for (j,other) in bases.iter().enumerate() {
            if visited[j] {continue;}
            charge_call_work(work,bases[i].len().saturating_add(1))?;
            if intersects(bases[i],other) {
                visited[j]=true;
                selected.push(j);
            }
        }
    }
    Some(selected)
}

fn contains_crossing(bases:&[&[(usize,bool)]],work:&mut usize)->Option<bool> {
    for (i,left) in bases.iter().enumerate() {
        for right in bases.iter().skip(i+1) {
            charge_call_work(work,left.len().saturating_add(1))?;
            if is_crossing(left,right) {return Some(true);}
        }
    }
    Some(false)
}

pub(super) fn accepts_basis(facts:&[Fact], basis:&[(usize,bool)],work:&mut usize)->Option<bool> {
    if facts.iter().any(|fact|fact.basis.as_slice()==basis) {return Some(true);}
    let mut bases=facts.iter().map(|fact|fact.basis.as_slice()).collect::<Vec<_>>();
    bases.push(basis);
    let positions=component(&bases,bases.len().checked_sub(1)?,&mut vec![false;bases.len()],work)?;
    let connected=positions.iter().map(|&i|bases[i]).collect::<Vec<_>>();
    if !contains_crossing(&connected,work)? {return Some(true);}
    if let [left,right]=connected.as_slice() {return Some(SharedCut::new(left,right).is_some());}
    Some(overlap_octagons::Overlap::new(&connected).is_some())
}

pub(super) struct CrossingPair {
    left:usize,
    right:usize,
    cut:SharedCut,
}

pub(super) enum CrossingRegion {
    Pair(CrossingPair),
    Group {indices:Vec<usize>, order:overlap_octagons::Overlap},
}

pub(super) fn separate(facts:&[Fact],work:&mut usize)->Option<(Vec<usize>,Vec<CrossingRegion>)> {
    let bases=facts.iter().map(|fact|fact.basis.as_slice()).collect::<Vec<_>>();
    let mut visited=vec![false;facts.len()];
    let mut laminar=Vec::new();
    let mut crossing=Vec::new();
    for n in 0..facts.len() {
        if visited[n] {continue;}
        let indices=component(&bases,n,&mut visited,work)?;
        let shape=indices.iter().map(|&i|bases[i]).collect::<Vec<_>>();
        if !contains_crossing(&shape,work)? {
            laminar.extend(indices);
        } else if let [left,right]=indices.as_slice() {
            let cut=SharedCut::new(bases[*left],bases[*right])?;
            crossing.push(CrossingRegion::Pair(CrossingPair{left:*left,right:*right,cut}));
        } else {
            let order=overlap_octagons::Overlap::new(&shape)?;
            crossing.push(CrossingRegion::Group{indices,order});
        }
    }
    Some((laminar,crossing))
}

impl CrossingRegion {
    pub(super) fn indices(&self)->Vec<usize> {
        match self {
            Self::Pair(pair)=>vec![pair.left,pair.right],
            Self::Group{indices,..}=>indices.clone(),
        }
    }

    pub(super) fn project_two_visible_groups(
        &self,row:&IntegerRow,facts:&[Fact],aliases:&HashMap<usize,usize>,work:&mut usize,
    )->Option<Option<Vec<Vec<Fact>>>> {
        let pair=match self {
            Self::Pair(pair)=>pair,
            Self::Group{indices,order}=>{
                let selected=indices.iter().map(|&index|facts.get(index)).collect::<Option<Vec<_>>>()?;
                return order.project_complete_groups(row,&selected,aliases,work);
            }
        };
        let left=facts.get(pair.left)?;
        let right=facts.get(pair.right)?;
        let cut=&pair.cut;
        let visible=|basis:&[(usize,bool)]|basis.iter().all(|(axis,_)|aliases.contains_key(axis));
        let hidden=|basis:&[(usize,bool)]|basis.iter().all(|(axis,_)|!aliases.contains_key(axis));
        if visible(&cut.shared) && visible(&cut.left) && hidden(&cut.right) {
            let omitted=group_sum(row,&cut.right,work)?;
            let allowed=minus(&right.domain,&omitted,work)?.affine_unit(cut.reflect_shared,&BigInt::default(),false);
            return Some(Some(vec![vec![left.clone(),canonical_fact(cut.shared.clone(),allowed)?]]));
        }
        if visible(&cut.shared) && visible(&cut.right) && hidden(&cut.left) {
            let omitted=group_sum(row,&cut.left,work)?;
            let allowed=minus(&left.domain,&omitted,work)?;
            return Some(Some(vec![vec![right.clone(),canonical_fact(cut.shared.clone(),allowed)?]]));
        }
        if !visible(&cut.left) || !visible(&cut.right) || !hidden(&cut.shared) {
            return Some(None);
        }
        let shared=group_sum(row,&cut.shared,work)?;
        let normalize_right=right.domain.affine_unit(cut.reflect_shared,&BigInt::default(),false);
        if [left.domain.as_ref(),&normalize_right,&shared].iter().any(|part|part.interval_count()!=1) {
            let order=overlap_octagons::Overlap::new(&[left.basis.as_slice(),right.basis.as_slice()])?;
            return order.project_complete_groups(row,&[left,right],aliases,work);
        }
        let (a,b)=left.domain.extremes()?;
        let (c,d)=normalize_right.extremes()?;
        let (p,q)=shared.extremes()?;
        let right_basis=cut.right.iter().map(|&(axis,sign)|(axis,sign^cut.reflect_shared)).collect::<Vec<_>>();
        let right_difference=right_basis.iter().map(|&(axis,sign)|(axis,!sign));
        let difference=cut.left.iter().copied().chain(right_difference).collect::<Vec<_>>();
        charge_call_work(work,difference.len().saturating_mul(2))?;
        // S is feasible exactly when its three closed intervals intersect.
        // The first two constraints compare each source face with S; the
        // third compares the two faces to each other, preserving dependency.
        Some(Some(vec![vec![
            canonical_fact(cut.left.clone(),IntegerSet::closed_interval(a-q,b-p)?)?,
            canonical_fact(right_basis,IntegerSet::closed_interval(c-q,d-p)?)?,
            canonical_fact(difference,IntegerSet::closed_interval(a-d,b-c)?)?,
        ]]))
    }

    pub(super) fn partial_group(
        &self,row:&IntegerRow,facts:&[Fact],aliases:&HashMap<usize,usize>,work:&mut usize,
    )->Option<(Vec<(usize,bool)>,IntegerSet)> {
        match self {
            Self::Pair(pair)=>{
                let left=&facts.get(pair.left)?.domain;
                let right=&facts.get(pair.right)?.domain;
                let solution=pair.cut.solve(row,left,right,work)??;
                let mut found=None;
                let groups=[(&pair.cut.left,solution.a),(&pair.cut.shared,solution.shared),(&pair.cut.right,solution.b)];
                for (basis,values) in groups {
                    if basis.iter().any(|(axis,_)|aliases.contains_key(axis)) {
                        if found.is_some() {return None;}
                        found=Some((basis.clone(),values));
                    }
                }
                found
            },
            Self::Group{indices,order}=>{
                let selected=indices.iter().map(|&index|facts.get(index)).collect::<Option<Vec<_>>>()?;
                order.partial_group(row,&selected,aliases,work)
            },
        }
    }

    pub(super) fn project(&self,row:&mut IntegerRow,facts:&mut [Fact],work:&mut usize)->Option<bool> {
        match self {
            Self::Pair(pair)=>pair.project(row,facts,work),
            Self::Group{indices,order}=>{
                let selected=indices.iter().map(|&index|facts.get(index)).collect::<Option<Vec<_>>>()?;
                order.project(row,&selected,work)
            },
        }
    }

    pub(super) fn witness(&self,row:&mut IntegerRow,facts:&[Fact],work:&mut usize)->Option<()> {
        match self {
            Self::Pair(pair)=>pair.witness(row,facts,work),
            Self::Group{indices,order}=>{
                let selected=indices.iter().map(|&index|facts.get(index)).collect::<Option<Vec<_>>>()?;
                order.witness(row,&selected,work)
            },
        }
    }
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
