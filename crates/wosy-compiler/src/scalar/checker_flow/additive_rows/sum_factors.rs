//! A complete region for each independent signed Unit-coefficient sum.
//!
//! Each fact keeps its original terms and exact set of permitted totals.
//! Intersecting unary domains cannot erase the relation between the remaining
//! terms. Domains and witness points are derived by interval addition, never
//! by enumerating a wide integer interval.
use super::*;

mod crossing_parts;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in super::super) struct Fact {
    pub(in super::super) basis: Rc<Vec<(usize, bool)>>,
    domain: Rc<IntegerSet>,
}

pub(super) fn overlaps(row: &IntegerRow, form: &AdditiveForm) -> bool {
    row.additive_sum_facts.as_deref().is_some_and(|facts|
        facts.iter().any(|fact| fact.basis.iter().any(|(axis, _)| form.terms.contains_key(axis))))
}

fn compatible_basis(row: &IntegerRow, basis: &[(usize, bool)], work: &mut usize) -> Option<bool> {
    if row.has_closed_radix() || row.entry.is_some()
        || basis.iter().any(|(axis, _)| *axis >= row.additive_parameter_count || row.canonical_axis(*axis) != *axis
            || row.order_mentions(*axis))
    {return Some(false);}
    match row.additive_sum_facts.as_deref() {
        Some(facts)=>crossing_parts::accepts_basis(facts,basis,work),
        None=>Some(true),
    }
}

fn add_domains(left: &IntegerSet, right: &IntegerSet, work: &mut usize) -> Option<IntegerSet> {
    charge_call_work(work, left.interval_count().saturating_add(right.interval_count()).saturating_add(1))?;
    if let Some(value) = right.singleton_value() {
        return Some(left.affine_unit(false, value, false));
    }
    if let Some(value) = left.singleton_value() {
        return Some(right.affine_unit(false, value, false));
    }
    let mut intervals = Vec::new();
    for (lo, hi) in left.intervals() {
        for (begin, end) in right.intervals() {
            charge_call_work(work, 1)?;
            intervals.push(IntegerSet::closed_interval(lo + begin, hi + end)?);
        }
    }
    let merge_log = usize::BITS - intervals.len().leading_zeros();
    charge_call_work(work, intervals.len().saturating_mul(merge_log as usize + 1))?;
    Some(IntegerSet::union(intervals.iter()))
}

fn components(row: &IntegerRow, basis: &[(usize, bool)], work: &mut usize) -> Option<Vec<IntegerSet>> {
    basis.iter().map(|&(axis, negated)| {
        let set = row.get(axis)?;
        charge_call_work(work, set.interval_count())?;
        Some(set.affine_unit(negated, &BigInt::default(), false))
    }).collect()
}

fn suffix(groups: &[IntegerSet], work: &mut usize) -> Option<Vec<IntegerSet>> {
    let mut parts = vec![IntegerSet::singleton(&BigInt::default())];
    for group in groups.iter().rev() {
        parts.push(add_domains(group, parts.last()?, work)?);
    }
    parts.reverse();
    Some(parts)
}

fn exact_intersection(a: &IntegerSet, b: &IntegerSet, work: &mut usize) -> Option<Option<IntegerSet>> {
    charge_call_work(work, a.interval_count().saturating_add(b.interval_count()))?;
    Some(match a.intersection(b) {
        IntegerIntersection::Empty => None,
        IntegerIntersection::Unchanged => Some(a.clone()),
        IntegerIntersection::Changed(selected) => Some(selected),
    })
}

fn compatible_shape(form: &AdditiveForm) -> Option<(Vec<(usize, bool)>, BigInt, bool)> {
    if form.terms.len() < 2 { return None; }
    let first = form.terms.first_key_value()?.1;
    let reflected = first.sign() == num_bigint::Sign::Minus;
    let scale = if reflected { -first } else { first.clone() };
    let basis = form.terms.iter().map(|(&axis, coefficient)| {
        let minus = coefficient.sign() == num_bigint::Sign::Minus;
        let magnitude = if minus { -coefficient } else { coefficient.clone() };
        (magnitude == scale).then_some((axis, minus ^ reflected))
    }).collect::<Option<Vec<_>>>()?;
    Some((basis, scale, reflected))
}

// When a lexical comparison precedes an arithmetic statement, the
// earlier exact signed coordinate relation still applies. Move its full
// connected order component into the arithmetic region, not only the
// bounds directly touched by this one observed sum.
fn lift_orders(
    row:&IntegerRow, basis:&[(usize,bool)], work:&mut usize,
)->Option<Option<IntegerRow>> {
    if row.entry.is_some() || row.has_closed_radix() {return Some(None);}
    let edges=row.joint_orders();
    let mut reachable=basis.iter().map(|&(axis,_)|axis).collect::<HashSet<_>>();
    let mut added=vec![false;edges.len()];
    loop {
        let mut changed=false;
        for (index,edge) in edges.iter().enumerate() {
            charge_call_work(work,1)?;
            if !added[index] && (reachable.contains(&edge.left)||reachable.contains(&edge.right)) {
                if edge.left==edge.right || [edge.left,edge.right].iter().any(|&axis|
                    axis>=row.additive_parameter_count || row.canonical_axis(axis)!=axis)
                {return Some(None);}
                added[index]=true;
                reachable.extend([edge.left,edge.right]);
                changed=true;
            }
        }
        if !changed {break;}
    }
    if !added.iter().any(|&chosen|chosen) {return Some(None);}
    let mut lifted=row.clone();
    let kept=edges.iter().zip(&added).filter_map(|(edge,&chosen)|(!chosen).then(||edge.clone())).collect::<Vec<_>>();
    lifted.order_facts=(!kept.is_empty()).then(||Rc::new(kept));
    for (edge,&chosen) in edges.iter().zip(&added) {
        if !chosen {continue;}
        let terms=edge.sum_terms();
        let bounds=suffix(&components(row,&terms,work)?,work)?.into_iter().next()?;
        let cut=bounds.keep_relation(IntegerRelation::from_operator(&BinaryOperator::LessEqual)?,&edge.limit);
        if cut.is_empty() {return None;}
        let fact=canonical_fact(terms.to_vec(),cut)?;
        if !compatible_basis(&lifted,&fact.basis,work)? {return Some(None);}
        if !attach(&mut lifted,fact,work)? {return None;}
    }
    if !compatible_basis(&lifted,basis,work)? {return Some(None);}
    close(lifted,work)
}

/// A new sum face or another cut of the same face. A different overlapping
/// form is left to the more general relation engine, never approximated.
pub(super) fn visit(
    row: &IntegerRow, form: &AdditiveForm, relation: IntegerRelation, selected: [bool;2],
    work: &mut usize, accept: &mut dyn FnMut(Cow<'_, IntegerRow>, usize, &mut usize) -> Option<bool>,
) -> Option<Option<bool>> {
    let Some((basis, scale, reflected)) = compatible_shape(form) else { return Some(None); };
    if (basis.len()>2 || overlaps(row,form)) && basis.iter().any(|&(axis,_)|row.order_mentions(axis)) {
        if let Some(lifted)=lift_orders(row,&basis,work)? {
            return visit(&lifted,form,relation,selected,work,
                &mut |piece,lane,work| accept(Cow::Owned(piece.into_owned()),lane,work));
        }
        return Some(None);
    }
    // A two-term sum may be observed before the containing face.
    if basis.len()==2 && basis[0].1!=basis[1].1 && !overlaps(row,form) { return Some(None); }
    if !compatible_basis(row, &basis, work)? { return Some(None); }
    let mut relation = relation;
    let mut limit = -&form.constant;
    if reflected { relation = relation.reversed(); limit = -limit; }
    let (limit, relation) = super::scaled_cut(limit, &scale, relation)?;
    let existing = row.additive_sum_facts.as_deref().and_then(|facts|
        facts.iter().position(|fact| fact.basis.as_slice() == basis));
    let sums = if let Some(where_) = existing {
        row.additive_sum_facts.as_deref()?.get(where_)?.domain.as_ref().clone()
    } else {
        let values = components(row, &basis, work)?;
        suffix(&values, work)?.into_iter().next()?
    };
    let basis = Rc::new(basis);
    for (lane, enabled) in selected.into_iter().enumerate() {
        if !enabled { continue; }
        let kept = sums.keep_relation(if lane == 1 {relation} else {relation.complement()}, &limit);
        if kept.is_empty() { continue; }
        if kept == sums {
            if accept(Cow::Borrowed(row), lane, work)? { return Some(Some(true)); }
            continue;
        }
        charge_call_work(work, row.len())?;
        let mut piece = row.clone();
        let facts = Rc::make_mut(piece.additive_sum_facts.get_or_insert_with(Default::default));
        let fact = Fact { basis: Rc::clone(&basis), domain: Rc::new(kept) };
        if let Some(at) = existing { facts[at] = fact; } else { facts.push(fact); }
        if let Some(piece) = close(piece, work)? {
            if accept(Cow::Owned(piece), lane, work)? { return Some(Some(true)); }
        }
    }
    Some(Some(false))
}

#[derive(Clone, Copy)]
enum Part {
    Child { node: usize, reflected: bool },
    Axis { slot: usize, reflected: bool },
}

struct Forest {
    roots: Vec<usize>,
    children_first: Vec<usize>,
    parts: Vec<Vec<Part>>,
}

fn nested_orientation(parent: &[(usize,bool)], child: &[(usize,bool)]) -> Option<bool> {
    let mut flip=None;
    for &(axis, sign) in child {
        let position=parent.binary_search_by_key(&axis, |&(axis,_)| axis).ok()?;
        let difference=parent[position].1 ^ sign;
        if flip.is_some_and(|seen| seen != difference) { return None; }
        flip=Some(difference);
    }
    flip
}

fn forest(facts: &[Fact], work: &mut usize) -> Option<Forest> {
    let mut ancestors=vec![None; facts.len()];
    for (child,fact) in facts.iter().enumerate() {
        let mut closest=None;
        for (candidate,parent) in facts.iter().enumerate() {
            charge_call_work(work,fact.basis.len().saturating_add(1))?;
            if parent.basis.len()<=fact.basis.len() {continue;}
            let Some(reflected)=nested_orientation(&parent.basis,&fact.basis) else {continue;};
            if closest.is_none_or(|(_,_,size)| parent.basis.len()<size) {
                closest=Some((candidate,reflected,parent.basis.len()));
            }
        }
        ancestors[child]=closest.map(|(node,reflected,_)|(node,reflected));
    }
    let mut parts=vec![Vec::new();facts.len()];
    let mut roots=Vec::new();
    for (node, parent) in ancestors.into_iter().enumerate() {
        if let Some((parent,reflected))=parent {parts[parent].push(Part::Child{node,reflected});}
        else {roots.push(node);}
    }
    for (node,fact) in facts.iter().enumerate() {
        let mut covered=HashSet::new();
        for &part in &parts[node] {
            let Part::Child {node:child,..}=part else {return None;};
            covered.extend(facts[child].basis.iter().map(|&(axis,_)|axis));
        }
        parts[node].extend(fact.basis.iter().filter_map(|&(slot,reflected)|
            (!covered.contains(&slot)).then_some(Part::Axis{slot,reflected})));
    }
    let mut children_first=(0..facts.len()).collect::<Vec<_>>();
    children_first.sort_unstable_by_key(|&node|facts[node].basis.len());
    Some(Forest{roots,children_first,parts})
}

fn node_parts(
    row:&IntegerRow, domains:&[IntegerSet], parts:&[Part], work:&mut usize,
) -> Option<Vec<IntegerSet>> {
    parts.iter().map(|&part| {
        let (original,reflected)=match part {
            Part::Axis {slot,reflected}=>(row.get(slot)?.as_ref(),reflected),
            Part::Child {node,reflected}=>(domains.get(node)?,reflected),
        };
        charge_call_work(work,original.interval_count())?;
        Some(original.affine_unit(reflected,&BigInt::default(),false))
    }).collect()
}

/// Bottom-up exact total domains and top-down projections through a
/// forest of same-or-reflected nested signed sum constraints.
pub(super) fn close(mut row:IntegerRow,work:&mut usize)->Option<Option<IntegerRow>> {
    let Some(facts)=row.additive_sum_facts.take() else {return Some(Some(row));};
    let (laminar,pairs)=crossing_parts::separate(&facts,work)?;
    let mut all=Rc::unwrap_or_clone(facts);
    for pair in &pairs {
        if !pair.project(&mut row,&mut all,work)? {return Some(None);}
    }
    let facts=laminar.iter().map(|&index|all[index].clone()).collect::<Vec<_>>();
    let structure=forest(&facts,work)?;
    let mut domains=vec![IntegerSet::default();facts.len()];
    for &node in &structure.children_first {
        let fact=&facts[node];
        if !compatible_basis(&row,&fact.basis,work)? {return None;}
        let components=node_parts(&row,&domains,&structure.parts[node],work)?;
        let rest=suffix(&components,work)?;
        let Some(domain)=exact_intersection(&fact.domain,rest.first()?,work)? else {return Some(None);};
        domains[node]=domain;
    }
    let zero=BigInt::default();
    for &node in structure.children_first.iter().rev() {
        let components=node_parts(&row,&domains,&structure.parts[node],work)?;
        let rest=suffix(&components,work)?;
        let total=domains[node].clone();
        let mut preceding=IntegerSet::singleton(&zero);
        for (position,(&part,previous)) in structure.parts[node].iter().zip(&components).enumerate() {
            let others=add_domains(&preceding,rest.get(position+1)?,work)?;
            let possible=add_domains(&total,&others.affine_unit(true,&zero,false),work)?;
            let Some(domain)=exact_intersection(previous,&possible,work)? else {return Some(None);};
            match part {
                Part::Child{node,reflected}=>domains[node]=domain.affine_unit(reflected,&zero,false),
                Part::Axis{slot,reflected}=>{
                    let original=domain.affine_unit(reflected,&zero,false);
                    if row.get(slot)?.as_ref()!=&original {
                        row.charge_affine_replacement(slot,original.interval_count(),work)?;
                        row.replace_domain(slot,Rc::new(original));
                    }
                }
            }
            preceding=add_domains(&preceding,previous,work)?;
        }
    }
    for (index,domain) in laminar.into_iter().zip(domains) {
        all[index].domain=Rc::new(domain);
    }
    row.additive_sum_facts=Some(Rc::new(all));
    Some(Some(row))
}

pub(super) fn realize(row:IntegerRow,work:&mut usize)->Option<Option<IntegerRow>> {
    let Some(mut row)=close(row,work)? else {return Some(None);};
    let Some(facts)=row.additive_sum_facts.take() else {return Some(Some(row));};
    let (laminar,pairs)=crossing_parts::separate(&facts,work)?;
    for pair in &pairs {pair.witness(&mut row,&facts,work)?;}
    let facts=laminar.iter().map(|&index|facts[index].clone()).collect::<Vec<_>>();
    let structure=forest(&facts,work)?;
    let domains=facts.iter().map(|fact|fact.domain.as_ref().clone()).collect::<Vec<_>>();
    let mut pending=structure.roots.iter().map(|&node|Some((node,domains.get(node)?.extremes()?.0.clone())))
        .collect::<Option<Vec<_>>>()?;
    let zero=BigInt::default();
    while let Some((node,mut total))=pending.pop() {
        let components=node_parts(&row,&domains,&structure.parts[node],work)?;
        let rest=suffix(&components,work)?;
        for (position,(&part,original)) in structure.parts[node].iter().zip(&components).enumerate() {
            let shifted=rest.get(position+1)?.affine_unit(true,&total,false);
            let selected=exact_intersection(original,&shifted,work)??;
            let amount=selected.extremes()?.0;
            total-=amount;
            match part {
                Part::Child{node,reflected}=>pending.push((node,if reflected {-amount} else {amount.clone()})),
                Part::Axis{slot,reflected}=>{
                    let source=if reflected {-amount} else {amount.clone()};
                    row.charge_affine_replacement(slot,1,work)?;
                    row.replace_domain(slot,Rc::new(IntegerSet::singleton(&source)));
                }
            }
        }
        if total!=zero {return None;}
    }
    Some(Some(row))
}

pub(super) fn promote_pair_overlaps(
    row:&IntegerRow, form:&AdditiveForm,work:&mut usize,
)->Option<Option<Vec<IntegerRow>>> {
    let Some(facts)=&row.additive_sum_facts else {return Some(None);};
    let hits=facts.iter().filter(|fact|fact.basis.iter().any(|(axis,_)|form.terms.contains_key(axis))).collect::<Vec<_>>();
    if hits.is_empty() || hits.iter().any(|fact|fact.basis.len()!=2) {return Some(None);}
    if hits.iter().any(|fact|facts.iter().any(|other|!std::ptr::eq(*fact,other)
        && fact.basis.iter().any(|(axis,_)|other.basis.iter().any(|(index,_)|index==axis))))
    {return Some(None);}
    let mut base=row.clone();
    let retained=facts.iter().filter(|fact|!hits.iter().any(|hit|std::ptr::eq(*hit,*fact))).cloned().collect::<Vec<_>>();
    base.additive_sum_facts=(!retained.is_empty()).then(||Rc::new(retained));
    let mut active=vec![base];
    for fact in hits {
        let [(left,lf),(right,sign)]=fact.basis.as_slice() else {return None;};
        let mut next=Vec::new();
        for piece in active {
            for (low,high) in fact.domain.intervals() {
                charge_call_work(work,piece.len().saturating_add(1))?;
                let arcs=[
                    difference_bounds::Arc::signed(*left,*lf,*right,!*sign,high.clone()),
                    difference_bounds::Arc::signed(*right,!*sign,*left,*lf,-low),
                ];
                next.extend(piece.clone().normalize_orders(&arcs,work)?.0);
            }
        }
        active=next;
    }
    Some(Some(active))
}

fn canonical_fact(mut basis: Vec<(usize,bool)>, mut domain: IntegerSet) -> Option<Fact> {
    basis.sort_unstable_by_key(|&(axis,_)| axis);
    if basis.windows(2).any(|pair| pair[0].0 == pair[1].0) { return None; }
    if basis.first()?.1 {
        for (_, negative) in &mut basis { *negative = !*negative; }
        domain = domain.affine_unit(true,&BigInt::default(),false);
    }
    Some(Fact { basis:Rc::new(basis), domain:Rc::new(domain) })
}

fn attach(row: &mut IntegerRow, fact: Fact, work: &mut usize) -> Option<bool> {
    if !compatible_basis(row, &fact.basis, work)? { return None; }
    charge_call_work(work, fact.basis.len().saturating_add(1))?;
    let facts = Rc::make_mut(row.additive_sum_facts.get_or_insert_with(Default::default));
    if let Some(previous) = facts.iter_mut().find(|prior| prior.basis == fact.basis) {
        let Some(domain) = exact_intersection(&previous.domain,&fact.domain,work)? else { return Some(false); };
        previous.domain = Rc::new(domain);
    } else {
        facts.push(fact);
    }
    Some(true)
}

pub(in super::super) fn project_to_formals(
    source: &IntegerRow, mut child: IntegerRow, aliases: &HashMap<usize,usize>, work: &mut usize,
) -> Option<Vec<IntegerRow>> {
    let Some(facts) = &source.additive_sum_facts else { return Some(vec![child]); };
    child.additive_parameter_count = child.len();
    let (_,regions)=crossing_parts::separate(facts,work)?;
    let mut transferred=HashSet::new();
    let mut children=vec![child];
    for region in regions {
        let indices=region.indices();
        let any=indices.iter().any(|&index|facts[index].basis.iter().any(|(axis,_)|aliases.contains_key(axis)));
        let all=indices.iter().all(|&index|facts[index].basis.iter().all(|(axis,_)|aliases.contains_key(axis)));
        if !any || all {continue;}
        if let Some(projected)=region.project_two_visible_groups(source,facts,aliases,work)? {
            let mut states=Vec::new();
            for prior in children {
                for alternative in &projected {
                    charge_call_work(work,prior.len().saturating_add(alternative.len()))?;
                    let mut next=prior.clone();
                    let mut feasible=true;
                    for fact in alternative {
                        let slots=fact.basis.iter().map(|&(axis,sign)|
                            aliases.get(&axis).map(|&slot|(next.canonical_axis(slot),sign))).collect::<Option<Vec<_>>>()?;
                        if !attach(&mut next,canonical_fact(slots,fact.domain.as_ref().clone())?,work)? {
                            feasible=false;
                            break;
                        }
                    }
                    if feasible {states.push(next);}
                }
            }
            children=states;
            transferred.extend(indices);
            continue;
        }
        let (selected,domain)=region.partial_group(source,facts,aliases,work)?;
        let mut retained=Vec::new();
        let mut omitted=Vec::new();
        for (axis,sign) in selected {
            if let Some(&formal)=aliases.get(&axis) {
                retained.push((children.first()?.canonical_axis(formal),sign));
            } else {omitted.push((axis,sign));}
        }
        // A single complete aggregate group is projected exactly from
        // the joint region. If the call drops part of that group, subtract
        // the exact possible totals of those independent originals.
        let outside=components(source,&omitted,work)?;
        let permitted=suffix(&outside,work)?.into_iter().next()?;
        let allowed=add_domains(&domain,&permitted.affine_unit(true,&BigInt::default(),false),work)?;
        let fact=canonical_fact(retained,allowed)?;
        for child in &mut children {if !attach(child,fact.clone(),work)? {return None;}}
        transferred.extend(indices);
    }
    for (index,fact) in facts.iter().enumerate() {
        if transferred.contains(&index) {continue;}
        let mut basis=Vec::new();
        for &(axis, sign) in fact.basis.iter() {
            if let Some(&formal) = aliases.get(&axis) {
                basis.push((children.first()?.canonical_axis(formal), sign));
            }
        }
        if basis.is_empty() { continue; }
        let domain=if basis.len()==fact.basis.len() {
            fact.domain.as_ref().clone()
        } else {
            // Project omitted independent terms of one face. Overlapping
            // omitted terms of several faces need a joint witness.
            if facts.iter().any(|other| !std::ptr::eq(other,fact)
                && other.basis.iter().any(|(index,_)| fact.basis.binary_search_by_key(index,|&(axis,_)|axis).is_ok()))
            {return None;}
            let omitted=fact.basis.iter().copied().filter(|(axis,_)|!aliases.contains_key(axis)).collect::<Vec<_>>();
            let terms=components(source,&omitted,work)?;
            let range=suffix(&terms,work)?.into_iter().next()?;
            add_domains(&fact.domain,&range.affine_unit(true,&BigInt::default(),false),work)?
        };
        let relation = canonical_fact(basis, domain)?;
        for child in &mut children { if !attach(child,relation.clone(),work)? {return None;} }
    }
    let mut output=Vec::new();
    for child in children { if let Some(exact)=close(child,work)? { output.push(exact); } }
    (!output.is_empty()).then_some(output)
}

pub(in super::super) fn merge_returned(
    mut target: IntegerRow, formals: &[CallableHistoryOperand<'_>],
    facts: Option<&[Fact]>, parameter_count: usize, work: &mut usize,
) -> Option<Option<IntegerRow>> {
    let Some(facts) = facts else { return close(target,work); };
    target.additive_parameter_count = parameter_count;
    for fact in facts {
        let mut basis=Vec::new();
        let mut constant=BigInt::default();
        for &(slot, negated) in fact.basis.iter() {
            match formals.get(slot)? {
                CallableHistoryOperand::Axis(_, axis) => basis.push((target.canonical_axis(*axis), negated)),
                CallableHistoryOperand::Exact((_, value)) => {
                    if negated { constant -= *value; } else { constant += *value; }
                }
            }
        }
        let domain=fact.domain.affine_unit(false,&-constant,false);
        if basis.is_empty() {
            if !domain.contains(&BigInt::default()) { return Some(None); }
            continue;
        }
        if !attach(&mut target, canonical_fact(basis, domain)?, work)? { return Some(None); }
    }
    close(target,work)
}
