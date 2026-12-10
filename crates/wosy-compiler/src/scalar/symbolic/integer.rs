//! Exact integer difference constraints on mathematical integers. Typed
//! operations must prove they do not wrap before creating affine terms.

use super::GeneratedSymbol;
use num_bigint::BigInt;

/// Root/activation-local SSA identity. The engine allocates one name per
/// symbolic value rather than using a source ordinal as a dynamic identity.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct Variable(pub u64);

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Symbol {
    Input(Variable),
    Generated(GeneratedSymbol),
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Term {
    variable: Option<Symbol>,
    offset: BigInt,
}

impl Term {
    pub fn constant(value: impl Into<BigInt>) -> Self {
        Self { variable: None, offset: value.into() }
    }

    pub fn variable(variable: Variable) -> Self {
        Self { variable: Some(Symbol::Input(variable)), offset: 0.into() }
    }

    pub(crate) fn generated(id: GeneratedSymbol) -> Self {
        Self { variable: Some(Symbol::Generated(id)), offset: 0.into() }
    }

    pub fn exact_constant(&self) -> Option<&BigInt> {
        self.variable.is_none().then_some(&self.offset)
    }

    pub(super) fn is_binder_since(&self, boundary: &super::InputBoundary) -> bool {
        self.offset == BigInt::ZERO && matches!(&self.variable,
            Some(Symbol::Generated(symbol)) if boundary.includes(symbol))
    }

    pub(super) fn uses_preexisting_inputs(&self, boundary: &super::InputBoundary) -> bool {
        match &self.variable {
            None | Some(Symbol::Input(_)) => true,
            Some(Symbol::Generated(symbol)) => boundary.predates(symbol),
        }
    }

    /// Valid only once a caller has established mathematical addition, or for
    /// internal comparison terms which are not language numeric operations.
    pub fn translate(&self, offset: impl Into<BigInt>) -> Self {
        Self { variable: self.variable.clone(), offset: &self.offset + offset.into() }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Difference {
    pub left: Term,
    pub right: Term,
}

impl Difference {
    pub fn new(left: Term, right: Term) -> Self { Self { left, right } }

    pub(crate) fn translate(&self, offset: impl Into<BigInt>) -> Self {
        Self::new(self.left.translate(offset), self.right.clone())
    }

    pub(crate) fn negate(&self) -> Self { Self::new(self.right.clone(), self.left.clone()) }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Relation {
    Eq, Ne, Lt, Le, Gt, Ge,
}

impl Relation {
    pub fn negate(self) -> Self {
        match self {
            Self::Eq => Self::Ne, Self::Ne => Self::Eq, Self::Lt => Self::Ge,
            Self::Le => Self::Gt, Self::Gt => Self::Le, Self::Ge => Self::Lt,
        }
    }
}

/// Exact endpoint projections for one difference-domain term. A missing bound
/// is unbounded only in this domain; it does not summarize a machine type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IntegerBounds {
    pub low: Option<BigInt>,
    pub high: Option<BigInt>,
}

/// Conjunction of x - y <= c edges. None is a distinguished constant zero.
/// No depth/work quota is used; negative-cycle detection terminates in at
/// most the number of vertices on each finite conjunction.
#[derive(Clone, Debug, Default)]
pub struct IntegerSpace {
    edges: Vec<(Option<Symbol>, Option<Symbol>, BigInt)>,
}

impl IntegerSpace {
    fn le(&mut self, left: &Term, right: &Term, strict: bool) {
        let limit = &right.offset - &left.offset - BigInt::from(u8::from(strict));
        self.edges.push((right.variable.clone(), left.variable.clone(), limit));
    }

    /// Conditions describe branches. Disequality creates two alternatives;
    /// infeasible branches are retained neither in the graph nor at callers.
    pub fn refine(&self, terms: &Difference, relation: Relation) -> Vec<Self> {
        let Difference { left, right } = terms;
        let mut one = self.clone();
        match relation {
            Relation::Le => one.le(left, right, false),
            Relation::Lt => one.le(left, right, true),
            Relation::Ge => one.le(right, left, false),
            Relation::Gt => one.le(right, left, true),
            Relation::Eq => { one.le(left, right, false); one.le(right, left, false); }
            Relation::Ne => {
                let mut two = self.clone();
                one.le(left, right, true);
                two.le(right, left, true);
                return [one, two].into_iter().filter(Self::is_feasible).collect();
            }
        }
        one.is_feasible().then_some(one).into_iter().collect()
    }

    pub fn entails(&self, terms: &Difference, relation: Relation) -> bool {
        self.refine(terms, relation.negate()).is_empty()
    }

    pub fn within(&self, term: &Term, low: impl Into<BigInt>, high: impl Into<BigInt>) -> Option<Self> {
        self.refine(&Difference::new(term.clone(), Term::constant(low)), Relation::Ge)
            .into_iter().next()?
            .refine(&Difference::new(term.clone(), Term::constant(high)), Relation::Le)
            .into_iter().next()
    }

    pub(crate) fn intersection(&self, other: &Self) -> Option<Self> {
        let mut result = self.clone();
        for edge in &other.edges {
            if !result.edges.contains(edge) { result.edges.push(edge.clone()); }
        }
        result.is_feasible().then_some(result)
    }

    /// Every constraint in this conjunction follows from the other space.
    pub(crate) fn covers(&self, other: &Self) -> bool {
        self.edges.iter().all(|(from, to, weight)| {
            other.shortest(from, to).is_some_and(|minimum| &minimum <= weight)
        })
    }

    /// Each result rejects the first failed atom of the given disjunct,
    /// so results are disjoint and retain every remaining valuation.
    pub(crate) fn subtract(&self, removed: &Self) -> Vec<Self> {
        let mut still_matching = self.clone();
        let mut residual = Vec::new();
        for (from, to, weight) in &removed.edges {
            if still_matching.shortest(from, to).is_some_and(|bound| &bound <= weight) {
                continue;
            }
            let mut not_this_atom = still_matching.clone();
            // Not (to - from <= weight) is (from - to <= -weight - 1).
            not_this_atom.edges.push((to.clone(), from.clone(), -weight - 1));
            if not_this_atom.is_feasible() { residual.push(not_this_atom); }
            still_matching.edges.push((from.clone(), to.clone(), weight.clone()));
            if !still_matching.is_feasible() { break; }
        }
        residual
    }

    /// Eliminate exactly one introduced difference vertex. Incoming
    /// lower/upper bounds compose through it; integral closed intervals
    /// admit a witness precisely when all these composed inequalities hold.
    pub(crate) fn project_input_out(&self, input: &Term) -> Option<Self> {
        use std::collections::BTreeMap;
        let Some(Symbol::Generated(witness)) = &input.variable else { return None; };
        if input.offset != BigInt::from(0) { return None; }
        let removed = Some(Symbol::Generated(witness.clone()));
        let mut incoming = Vec::new();
        let mut outgoing = Vec::new();
        let mut projected = BTreeMap::new();
        let mut retain = |from: Option<Symbol>, to: Option<Symbol>, bound: BigInt| {
            if from == to { return; } // This space is already feasible.
            projected.entry((from, to)).and_modify(|old: &mut BigInt| {
                if bound < *old { *old = bound.clone(); }
            }).or_insert(bound);
        };
        for (from, to, weight) in &self.edges {
            match (*from == removed, *to == removed) {
                (true, true) => {},
                (true, false) => outgoing.push((to, weight)),
                (false, true) => incoming.push((from, weight)),
                (false, false) => retain(from.clone(), to.clone(), weight.clone()),
            }
        }
        for (from, a) in incoming {
            for (to, b) in &outgoing {
                retain(from.clone(), (*to).clone(), a + *b);
            }
        }
        Some(Self { edges: projected.into_iter().map(|((from, to), weight)| (from, to, weight)).collect() })
    }

    pub(crate) fn mentions_input_since(&self, boundary: &super::InputBoundary) -> bool {
        self.edges.iter().any(|(from, to, _)| [from, to].into_iter().any(|name| matches!(
            name, Some(Symbol::Generated(symbol)) if boundary.includes(symbol)
        )))
    }

    pub fn bounds(&self, term: &Term) -> IntegerBounds {
        if term.variable.is_none() {
            return IntegerBounds { low: Some(term.offset.clone()), high: Some(term.offset.clone()) };
        }
        IntegerBounds {
            low: self.shortest(&term.variable, &None).map(|distance| &term.offset - distance),
            high: self.shortest(&None, &term.variable).map(|distance| &term.offset + distance),
        }
    }

    pub fn difference_bounds(&self, difference: &Difference) -> IntegerBounds {
        let Difference { left, right } = difference;
        let offset = &left.offset - &right.offset;
        if left.variable == right.variable {
            return IntegerBounds { low: Some(offset.clone()), high: Some(offset) };
        }
        IntegerBounds {
            low: self.shortest(&left.variable, &right.variable).map(|edge| &offset - edge),
            high: self.shortest(&right.variable, &left.variable).map(|edge| &offset + edge),
        }
    }

    fn shortest(&self, source: &Option<Symbol>, target: &Option<Symbol>) -> Option<BigInt> {
        use std::collections::BTreeMap;
        let mut distance = BTreeMap::from([(source.clone(), BigInt::from(0))]);
        // A shortest path in this feasible graph never needs more edges
        // than the graph has. This number is an input property, not a quota.
        for _ in 0..self.edges.len() {
            let mut changed = false;
            for (from, to, weight) in &self.edges {
                if let Some(current) = distance.get(from) {
                    let next = current + weight;
                    if distance.get(to).is_none_or(|old| &next < old) {
                        distance.insert(to.clone(), next);
                        changed = true;
                    }
                }
            }
            if !changed { break; }
        }
        distance.remove(target)
    }

    pub fn is_feasible(&self) -> bool {
        use std::collections::BTreeMap;
        let zero = BigInt::from(0);
        let mut distances: BTreeMap<_, _> = self.edges.iter().flat_map(|(from, to, _)| [from, to])
            .map(|node| (node, zero.clone())).collect();
        for _ in 0..distances.len() {
            let mut changed = false;
            for (from, to, weight) in &self.edges {
                let next = &distances[&from] + weight;
                if next < distances[&to] {
                    distances.insert(to, next);
                    changed = true;
                }
            }
            if !changed { return true; }
        }
        self.edges.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn name(id: u64) -> Term { Term::variable(Variable(id)) }

    #[test]
    fn interval_endpoints_include_indirect_difference_edges() {
        let a = name(1);
        let b = name(2);
        let space = IntegerSpace::default().within(&a, 9, 100).unwrap()
            .refine(&Difference::new(a.clone(), b.clone()), Relation::Lt).remove(0)
            .refine(&Difference::new(b, Term::constant(27)), Relation::Le).remove(0);
        assert_eq!(space.bounds(&a.translate(-2)), IntegerBounds {
            low: Some(7.into()), high: Some(24.into()),
        });
    }

    #[test]
    fn transitive_guard_proves_a_relative_bound_without_concrete_inputs() {
        let (i, j, n) = (name(0), name(1), name(2));
        let facts = IntegerSpace::default().within(&i, 0, u64::MAX).unwrap()
            .refine(&Difference::new(i.clone(), j.clone()), Relation::Le).remove(0)
            .refine(&Difference::new(j, n.clone()), Relation::Lt).remove(0);
        assert!(facts.entails(&Difference::new(i, n), Relation::Lt));
    }

    #[test]
    fn equal_terms_do_not_have_a_disequality_path() {
        let (a, b) = (name(0), name(1));
        let terms = Difference::new(a, b);
        let facts = IntegerSpace::default().refine(&terms, Relation::Eq).remove(0);
        assert!(facts.refine(&terms, Relation::Ne).is_empty());
    }

    #[test]
    fn open_comparison_keeps_both_directions_and_handles_big_bounds() {
        let (a, b) = (name(0), name(1));
        let limit = (BigInt::from(1) << 128_usize) - BigInt::from(1);
        let facts = IntegerSpace::default().within(&a, 0, limit).unwrap();
        let terms = Difference::new(a.translate(2), b);
        assert_eq!(facts.refine(&terms, Relation::Ne).len(), 2);
        assert!(!facts.entails(&terms, Relation::Lt));
        assert!(!facts.entails(&terms, Relation::Ge));
    }
}
