//! Original lexical integer values in checked additive expressions.
//!
//! Stored formulas do not replace typed operations. Each newly evaluated
//! operation first proves its result is in the authored integer type. When a
//! predicate refers to a formula, it constrains the original coordinates,
//! not the independent bounding cells of computed locals.
use super::*;
use std::collections::BTreeMap;
mod sum_factors;
pub(super) use sum_factors::{
    Fact as SumFact, project_to_formals as sum_call_entry, merge_returned as merge_returned_sums,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct AdditiveForm {
    terms: BTreeMap<usize, BigInt>,
    constant: BigInt,
}

impl AdditiveForm {
    fn constant(value: BigInt) -> Self {
        Self { terms: BTreeMap::new(), constant: value }
    }

    fn binary(mut self, other: Self, subtract: bool) -> Self {
        self.constant += if subtract { -other.constant } else { other.constant };
        for (axis, coefficient) in other.terms {
            *self.terms.entry(axis).or_default() += if subtract { -coefficient } else { coefficient };
        }
        self.terms.retain(|_, coefficient| coefficient.bits() != 0);
        self
    }

    fn scale(mut self, factor: &BigInt) -> Self {
        if factor.bits() == 0 { return Self::constant(BigInt::default()); }
        self.constant *= factor;
        for coefficient in self.terms.values_mut() { *coefficient *= factor; }
        self
    }

    fn extrema(&self, row: &IntegerRow, work: &mut usize) -> Option<(BigInt, BigInt)> {
        let mut low = self.constant.clone();
        let mut high = low.clone();
        for (&axis, factor) in &self.terms {
            charge_call_work(work, 2 + usize::try_from(factor.bits() / 64).ok()?)?;
            let domain = row.get(axis)?;
            let (first, last) = domain.extremes()?;
            if factor.sign() == num_bigint::Sign::Minus {
                low += factor * last;
                high += factor * first;
            } else {
                low += factor * first;
                high += factor * last;
            }
        }
        Some((low, high))
    }
}

impl IntegerRow {
    pub(super) fn has_additive_forms(&self) -> bool {
        self.additive_forms.is_some() || self.additive_sum_facts.is_some()
    }

    pub(super) fn rewrite_additive_for_overwrite(&mut self,axis:usize,promoted:Option<usize>) {
        let Some(forms)=&mut self.additive_forms else {return;};
        if !forms.contains_key(&axis) {return;}
        let forms=Rc::make_mut(forms);
        if let Some(form)=forms.remove(&axis) {
            if let Some(promoted)=promoted { forms.insert(promoted,form); }
        }
        if forms.is_empty() {self.additive_forms=None;}
    }

    pub(super) fn write_checked_additive_context(
        &mut self,axis:usize,transform:&IntegerAffineTransform,min:&BigInt,max:&BigInt,work:&mut usize,
    )->Option<bool> {
        let root=self.canonical_axis(axis);
        let Some(old)=self.additive_forms.as_deref().and_then(|forms|forms.get(&root)) else {return Some(false);};
        // The checked counter still denotes a function of its original
        // inputs; no copy of the prior state is reinterpreted as new.
        let factor=BigInt::from(if transform.reflected {-1} else {1});
        let mut current=old.clone().scale(&factor);
        current.constant+=&transform.offset;
        self.install_contextual_additive(axis,current,min,max,work)?;
        Some(true)
    }

    pub(super) fn write_contextual_lexical_amount(
        &mut self, axis:usize, amount:usize, operation:AuthoredIntegerOperation,
        min:&BigInt,max:&BigInt,work:&mut usize,
    )->Option<()> {
        let subtract=match operation {
            AuthoredIntegerOperation::Add=>false,AuthoredIntegerOperation::Subtract=>true,_=>return None,
        };
        if self.entry.is_some() || self.has_closed_radix() {return None;}
        let current=self.additive_form(axis)?.binary(self.additive_form(amount)?,subtract);
        self.install_contextual_additive(axis,current,min,max,work)
    }

    fn install_contextual_additive(
        &mut self,axis:usize,current:AdditiveForm,min:&BigInt,max:&BigInt,work:&mut usize,
    )->Option<()> {
        let (lo,hi)=checked_additive_bounds(self,&current,min,max,work)?;
        let image=Rc::new(IntegerSet::closed_interval(lo,hi)?);
        let (equal,affine)=self.prepare_affine_overwrite(axis,false,work)?;
        self.overwrite_prepared(axis,image,false,equal);
        if let AffineOverwrite::Replace{old_anchor,component}=affine {
            self.replace_affine_component(old_anchor,component);
        }
        Rc::make_mut(self.additive_forms.get_or_insert_with(Default::default)).insert(axis,current);
        Some(())
    }

    fn additive_form(&self, axis: usize) -> Option<AdditiveForm> {
        let axis = self.canonical_axis(axis);
        if let Some(formula) = self.additive_forms.as_ref().and_then(|forms| forms.get(&axis)) {
            return Some(formula.clone());
        }
        if let Some(value) = self.get(axis)?.singleton_value() {
            return Some(AdditiveForm::constant(value.clone()));
        }
        // Unit-magnitude translations have already been authenticated.
        if let Some((class, mapping)) = self.affine_class(axis).and_then(|class|
            class.member(axis).map(|mapping| (class, mapping))) {
            return Some(AdditiveForm {
                terms: BTreeMap::from([(class.anchor, BigInt::from(if mapping.reflected {-1} else {1}))]),
                constant: mapping.offset.clone(),
            });
        }
        Some(AdditiveForm { terms: BTreeMap::from([(axis, BigInt::from(1))]), constant: BigInt::default() })
    }

    pub(super) fn append_additive(
        &mut self, operation: AuthoredIntegerOperation, left: IntegerCalculationOperand<'_>,
        right: IntegerCalculationOperand<'_>, ty: &ScalarType, work: &mut usize,
    ) -> Option<()> {
        if self.entry.is_some() || self.has_closed_radix() { return None; }
        let operand = |(literal, axis): IntegerCalculationOperand<'_>| {
            if let Some(literal) = literal {
                Some(AdditiveForm::constant(literal.clone()))
            } else {
                self.additive_form(axis?)
            }
        };
        let a = operand(left)?;
        let b = operand(right)?;
        let form = match operation {
            AuthoredIntegerOperation::Add => a.binary(b, false),
            AuthoredIntegerOperation::Subtract => a.binary(b, true),
            AuthoredIntegerOperation::Multiply if a.terms.is_empty() => b.scale(&a.constant),
            AuthoredIntegerOperation::Multiply if b.terms.is_empty() => a.scale(&b.constant),
            _ => return None,
        };
        let (min, max) = super::super::typecheck::integer_bounds(ty)?;
        let (lo,hi)=checked_additive_bounds(self,&form,&min,&max,work)?;
        append_additive_form(self,form,lo,hi)
    }

    pub(super) fn append_rank_result_formula(
        &mut self,terms:&[(super::projected_history_cursor::Atom,BigInt)],ty:&ScalarType,work:&mut usize,
    )->Option<()> {
        use super::projected_history_cursor::Atom;
        if self.entry.is_some() || self.has_closed_radix() {return None;}
        let mut form=AdditiveForm::constant(BigInt::default());
        for (atom,coefficient) in terms {
            let piece=match atom {
                Atom::Axis(axis)=>self.additive_form(*axis)?,
                Atom::Literal(value)=>AdditiveForm::constant(value.clone()),
                Atom::Affine(axis,map)=>self.additive_form(*axis)?
                    .scale(&BigInt::from(if map.reflected {-1} else {1}))
                    .binary(AdditiveForm::constant(map.offset.clone()),false),
            };
            charge_call_work(work,1)?;
            form=form.binary(piece.scale(coefficient),false);
        }
        let (min,max)=super::super::typecheck::integer_bounds(ty)?;
        let (low,high)=checked_additive_bounds(self,&form,&min,&max,work)?;
        append_additive_form(self,form,low,high)
    }

    pub(super) fn append_symbolic_integer_tree(
        &mut self, tape:&ExactIntegerTree<'_>,work:&mut usize,
    )->Option<()> {
        if self.entry.is_some() || self.has_closed_radix() || tape.casts!=0 {return None;}
        let mut stack=Vec::<AdditiveForm>::new();
        let mut bounds=None;
        for step in &tape.steps {
            match *step {
                ExactIntegerTreeStep::Literal(value)=>stack.push(AdditiveForm::constant(value.clone())),
                ExactIntegerTreeStep::Axis(axis)=>stack.push(self.additive_form(axis)?),
                ExactIntegerTreeStep::Operation(operation,layout)=>{
                    let b=stack.pop()?;
                    let a=stack.pop()?;
                    let form=match operation {
                        BinaryOperator::Add=>a.binary(b,false),
                        BinaryOperator::Subtract=>a.binary(b,true),
                        BinaryOperator::Multiply if a.terms.is_empty()=>b.scale(&a.constant),
                        BinaryOperator::Multiply if b.terms.is_empty()=>a.scale(&b.constant),
                        _=>return None,
                    };
                    let (_,min,max,_)=tape.layouts.get(layout)?;
                    // A reassociation cannot hide an invalid intermediate
                    // operation. Check the original order and typed bounds.
                    bounds=Some(checked_additive_bounds(self,&form,min,max,work)?);
                    stack.push(form);
                }
                ExactIntegerTreeStep::Convert(_)=>return None,
            }
        }
        if stack.len()!=1 {return None;}
        let (lo,hi)=bounds?;
        append_additive_form(self,stack.pop()?,lo,hi)
    }
}

fn checked_additive_bounds(
    row:&IntegerRow,form:&AdditiveForm,min:&BigInt,max:&BigInt,work:&mut usize,
)->Option<(BigInt,BigInt)> {
        let (low, high) = form.extrema(row, work)?;
        if &low < min || &high > max {
            // Rough bounds can exceed the domain even for a safe operation
            // after a relational branch. Prove both invalid ranges empty
            // against the authored entry facts before clamping the hull.
            for (operator, limit) in [(BinaryOperator::Less, min), (BinaryOperator::Greater, max)] {
                let bad = form.clone().binary(AdditiveForm::constant(limit.clone()), true);
                let relation = IntegerRelation::from_operator(&operator)?;
                if visit_form(row, bad, relation, [false, true], work, &mut |_, _, _| Some(true))? {
                    return None;
                }
            }
        }
    Some((low.max(min.clone()),high.min(max.clone())))
}

fn append_additive_form(row:&mut IntegerRow,form:AdditiveForm,low:BigInt,high:BigInt)->Option<()> {
    if form.terms.is_empty() {
        row.push(Rc::new(IntegerSet::singleton(&form.constant)));
    } else {
        let axis=row.len();
        row.push(Rc::new(IntegerSet::closed_interval(low,high)?));
        Rc::make_mut(row.additive_forms.get_or_insert_with(Default::default)).insert(axis,form);
    }
    Some(())
}

fn comparison(row: &IntegerRow, atom: &OrdinaryIntegerAtom<'_>) -> Option<(AdditiveForm, IntegerRelation)> {
    Some(match atom {
        OrdinaryIntegerAtom::Lexical([left, right], relation) =>
            (row.additive_form(*left)?.binary(row.additive_form(*right)?, true), *relation),
        OrdinaryIntegerAtom::Literal(axis, relation, limit) =>
            (row.additive_form(*axis)?.binary(AdditiveForm::constant((*limit).clone()), true), *relation),
    })
}

pub(super) fn visit_atom(
    row: &IntegerRow, atom: &OrdinaryIntegerAtom<'_>, selected: [bool; 2], work: &mut usize,
    accept: &mut impl FnMut(Cow<'_, IntegerRow>, usize, &mut usize) -> Option<bool>,
) -> Option<bool> {
    let (form, relation) = comparison(row, atom)?;
    visit_form(row, form, relation, selected, work, accept)
}

/// Larger linear predicates of a terminal Require need an actual false
/// original argument, not a materialized array of every satisfying integer.
/// A box extremum is attained if none of these coordinates occur in a
/// retained joint constraint. Do not reuse this point for a continuation,
/// for a later short-circuit operand, or for a correlated input box.
pub(super) fn terminal_failure(
    row: &IntegerRow, atom: &OrdinaryIntegerAtom<'_>, work: &mut usize,
) -> Option<Option<IntegerRow>> {
    let (form, relation) = comparison(row, atom)?;
    let zero = BigInt::default();
    let (low, high) = form.extrema(row, work)?;
    if relation.accepts_closed(&low, &high, &zero) {
        return Some(None);
    }
    if sum_factors::overlaps(row, &form) {
        let mut first = None;
        visit_form(row, form, relation, [true, false], work, &mut |witness, _, _| {
            first = Some(witness.into_owned());
            Some(true)
        })?;
        return Some(first);
    }
    let normalized = form.terms.len() < 2
        || (form.terms.len() == 2 && {
            let mut coefficients = form.terms.values();
            let first = coefficients.next()?;
            let second = coefficients.next()?;
            first == second || first == &-second
        });
    if normalized {
        let mut first = None;
        visit_form(row, form, relation, [true, false], work, &mut |witness, _, _| {
            first = Some(witness.into_owned());
            Some(true)
        })?;
        return Some(first);
    }
    if row.joint_orders().iter().any(|order|
        form.terms.contains_key(&order.left) || form.terms.contains_key(&order.right))
    {
        return None;
    }
    if form.terms.len()==2 && relation.accepts(low.cmp(&zero))
        && relation.accepts(high.cmp(&zero)) && !relation.accepts(std::cmp::Ordering::Equal)
    {
        return bounded_weighted_zero(row,&form,work);
    }
    let choose_low = if !relation.accepts(low.cmp(&zero)) { true }
        else if !relation.accepts(high.cmp(&zero)) { false }
        else {
            // The equality point is absent when the constant violates
            // the coefficient lattice, regardless of individual input
            // domains. A matching residue alone is not an equality proof.
            let gcd = form.terms.values().try_fold(BigInt::default(), |mut a, b| {
                let mut b = if b.sign() == num_bigint::Sign::Minus { -b } else { b.clone() };
                while b.bits() != 0 {
                    charge_call_work(work, 1)?;
                    let remainder = a % &b;
                    a = b;
                    b = remainder;
                }
                Some(a)
            })?;
            if gcd.bits() != 0 && (&form.constant % gcd).bits() != 0 {
                return Some(None);
            }
            return None;
        };
    charge_call_work(work, row.len().saturating_add(1))?;
    let mut witness = row.clone();
    for (&axis, coefficient) in &form.terms {
        let (low, high) = row.get(axis)?.extremes()?;
        let value = if choose_low ^ (coefficient.sign() == num_bigint::Sign::Minus) { low } else { high };
        witness.charge_affine_replacement(axis, 1, work)?;
        witness.replace_domain(axis, Rc::new(IntegerSet::singleton(value)));
    }
    Some(Some(witness))
}

// Two independent integer coordinates allow the complete linear
// solution x=x0+dx*k and y=y0+dy*k. Intersect those two ranges of k
// for every pair of actual domain intervals, including holes, without
// enumerating even one interval's values.
fn bounded_weighted_zero(row:&IntegerRow,form:&AdditiveForm,work:&mut usize)
    ->Option<Option<IntegerRow>>
{
    use num_bigint::Sign::Minus;
    let mut terms=form.terms.iter();
    let (&x,a)=terms.next()?;
    let (&y,b)=terms.next()?;
    if terms.next().is_some() || row.affine_class(x).is_some() || row.affine_class(y).is_some() {
        return None;
    }
    let abs=|n:&BigInt| if n.sign()==Minus {-n} else {n.clone()};
    let (mut m,mut n)=(abs(a),abs(b));
    let (mut u,mut next_u)=(BigInt::from(1u8),BigInt::default());
    let (mut v,mut next_v)=(BigInt::default(),BigInt::from(1u8));
    while n.bits()!=0 {
        charge_call_work(work,1+usize::try_from((m.bits()+n.bits())/64).ok()?)?;
        let q=&m/&n;
        (m,n)=(n.clone(),m-&q*&n);
        (u,next_u)=(next_u.clone(),u-&q*&next_u);
        (v,next_v)=(next_v.clone(),v-&q*&next_v);
    }
    let wanted=-&form.constant;
    if (&wanted%&m).bits()!=0 {return Some(None);}
    let scale=&wanted/&m;
    let x0=(if a.sign()==Minus {-u} else {u}) * &scale;
    let y0=(if b.sign()==Minus {-v} else {v}) * &scale;
    let dx=b/&m;
    let dy=-a/&m;
    let floor=|num:BigInt,den:&BigInt| {
        let q=&num/den;
        if num.sign()==Minus && (num%den).bits()!=0 {q-1u8} else {q}
    };
    let times=|lo:&BigInt,hi:&BigInt,origin:&BigInt,delta:&BigInt| {
        if delta.sign()==Minus {
            let pos=-delta;
            (-floor(hi-origin,&pos),floor(origin-lo,&pos))
        } else {
            (-floor(origin-lo,delta),floor(hi-origin,delta))
        }
    };
    let xs=row.get(x)?;
    let ys=row.get(y)?;
    for (xl,xh) in xs.intervals() {
        let (x_first,x_last)=times(xl,xh,&x0,&dx);
        for (yl,yh) in ys.intervals() {
            charge_call_work(work,1)?;
            let (y_first,y_last)=times(yl,yh,&y0,&dy);
            let k=x_first.clone().max(y_first);
            if k>x_last || k>y_last {continue;}
            let xv=&x0+&dx*&k;
            let yv=&y0+&dy*&k;
            debug_assert!(xs.contains(&xv)&&ys.contains(&yv)&&a*&xv+b*&yv==wanted);
            charge_call_work(work,row.len().saturating_add(1))?;
            let mut chosen=row.clone();
            chosen.charge_affine_replacement(x,1,work)?;
            chosen.charge_affine_replacement(y,1,work)?;
            chosen.replace_domain(x,Rc::new(IntegerSet::singleton(&xv)));
            chosen.replace_domain(y,Rc::new(IntegerSet::singleton(&yv)));
            return Some(Some(chosen));
        }
    }
    Some(None)
}

fn visit_form(
    row: &IntegerRow, form: AdditiveForm, relation: IntegerRelation, selected: [bool; 2],
    work: &mut usize, accept: &mut dyn FnMut(Cow<'_, IntegerRow>, usize, &mut usize) -> Option<bool>,
) -> Option<bool> {
    use std::cmp::Ordering::Equal;
    let zero = BigInt::default();
    let (low, high) = form.extrema(row, work)?;
    let uniform = if low == high {
        Some(relation.accepts(low.cmp(&zero)))
    } else if low > zero || high < zero {
        Some(relation.accepts(low.cmp(&zero)))
    } else if relation.accepts(low.cmp(&zero)) == relation.accepts(high.cmp(&zero))
        && relation.accepts(low.cmp(&zero)) == relation.accepts(Equal) {
        Some(relation.accepts(Equal))
    } else { None };
    if let Some(value) = uniform {
        return if selected[value as usize] { accept(Cow::Borrowed(row), value as usize, work) } else { Some(false) };
    }
    if let Some(stopped) = sum_factors::visit(row, &form, relation, selected, work, &mut |piece,lane,work| accept(piece,lane,work))? {
        return Some(stopped);
    }
    let shares_sum_term = sum_factors::overlaps(row, &form);
    if shares_sum_term && form.terms.len() == 2 {
        if let Some(projected) = sum_factors::promote_pair_overlaps(row, &form, work)? {
            for exact in projected {
                if visit_form(&exact, form.clone(), relation, selected, work,
                    &mut |piece, lane, work| accept(Cow::Owned(piece.into_owned()), lane, work))?
                { return Some(true); }
            }
            return Some(false);
        }
    }
    let terms = form.terms.into_iter().collect::<Vec<_>>();
    let offset = -form.constant;
    let absolute = |value: &BigInt| {
        if value.sign() == num_bigint::Sign::Minus { -value } else { value.clone() }
    };
    // Factor a common positive scale before selecting a relation. If the
    // right hand side is between consecutive representable outputs, exact
    // equality is impossible and strictness changes at the floor.
    let factor = match terms.as_slice() {
        [(_, coefficient)] => absolute(coefficient),
        [(_, a), (_, b)] if absolute(a) == absolute(b) => absolute(a),
        _ => return None,
    };
    let (offset, relation) = scaled_cut(offset, &factor, relation)?;
    match terms.as_slice() {
        [(axis, coefficient)] => {
            let (relation, bound) = if coefficient.sign() == num_bigint::Sign::Minus {
                (relation.reversed(), -offset)
            } else { (relation, offset) };
            if !shares_sum_term {
                return IntegerInputs::visit_ordinary_bound(row, *axis, relation, &bound, None, selected, work,
                    &mut |piece,lane,work| accept(piece,lane,work));
            }
            IntegerInputs::visit_ordinary_bound(row, *axis, relation, &bound, None, selected, work,
                &mut |piece, lane, work| match piece {
                    Cow::Borrowed(_) => accept(piece, lane, work),
                    Cow::Owned(piece) => match sum_factors::close(piece, work)? {
                        Some(piece) => accept(Cow::Owned(piece), lane, work),
                        None => Some(false),
                    },
                })
        }
        [(left, lc), (right, rc)] if !shares_sum_term => {
            let lf = lc.sign() == num_bigint::Sign::Minus;
            let rf = rc.sign() != num_bigint::Sign::Minus;
            for (lane, enabled) in selected.into_iter().enumerate() {
                if !enabled { continue; }
                let relation = if lane == 1 { relation } else { relation.complement() };
                for alternatives in super::difference_bounds::signed_comparison_alternatives(
                    *left, lf, *right, rf, &offset, relation,
                ) {
                    for retained in row.clone().normalize_orders(&alternatives, work)?.0 {
                        if accept(Cow::Owned(retained), lane, work)? { return Some(true); }
                    }
                }
            }
            Some(false)
        }
        _ => None,
    }
}

fn scaled_cut(bound: BigInt, factor: &BigInt, relation: IntegerRelation) -> Option<(BigInt, IntegerRelation)> {
    use std::cmp::Ordering::{Less, Greater};
    let residue = &bound % factor;
    let mut quotient = bound / factor;
    let zero = BigInt::default();
    if residue == zero { return Some((quotient, relation)); }
    if residue < zero { quotient -= 1u8; }
    let operator = match (relation.accepts(Less), relation.accepts(Greater)) {
        (true, false) => BinaryOperator::LessEqual,
        (false, true) => BinaryOperator::Greater,
        // Compared with a constant known between represented integers,
        // all values satisfy inequality, and none satisfy equality.
        (true, true) => return Some((quotient, relation.intersection(relation.complement()).complement())),
        (false, false) => return Some((quotient, relation.intersection(relation.complement()))),
    };
    Some((quotient, IntegerRelation::from_operator(&operator)?))
}

pub(super) fn realize_rows(rows: Vec<IntegerRow>, work: &mut usize) -> Option<Vec<IntegerRow>> {
    let mut result = Vec::with_capacity(rows.len());
    for row in rows {
        let Some(mut row) = sum_factors::realize(row, work)? else { continue; };
        let Some(forms) = row.additive_forms.take() else {
            result.push(row);
            continue;
        };
        let mut axes = forms.values().flat_map(|form| form.terms.keys().copied()).collect::<Vec<_>>();
        axes.sort_unstable();
        axes.dedup();
        // A tightened minimum participates in an actual integer solution.
        // Pin one coordinate at a time and close the remaining joint region.
        let mut active = vec![row];
        for axis in axes {
            let mut next = Vec::new();
            for mut row in active {
                let value = row.get(axis)?.intervals().next()?.0.clone();
                row.charge_affine_replacement(axis, 1, work)?;
                row.replace_domain(axis, Rc::new(IntegerSet::singleton(&value)));
                next.extend(row.normalize_orders(&[], work)?.0);
            }
            active = next;
        }
        for mut row in active {
            for (&axis, form) in forms.iter() {
                let (low, high) = form.extrema(&row, work)?;
                if low != high { return None; }
                row.charge_affine_replacement(axis, 1, work)?;
                row.replace_domain(axis, Rc::new(IntegerSet::singleton(&low)));
            }
            result.push(row);
        }
    }
    Some(result)
}
