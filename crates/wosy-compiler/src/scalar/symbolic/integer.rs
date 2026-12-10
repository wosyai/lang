//! Exact integer difference constraints on mathematical integers. Typed
//! operations must prove they do not wrap before creating affine terms.

use super::GeneratedSymbol;
use num_bigint::{BigInt, BigUint};
use std::sync::Arc;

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

    pub(super) fn separated(&self) -> (Option<Self>, &BigInt) {
        (self.variable.as_ref().map(|symbol| Self { variable: Some(symbol.clone()), offset: BigInt::ZERO }),
            &self.offset)
    }

    pub fn exact_constant(&self) -> Option<&BigInt> {
        self.variable.is_none().then_some(&self.offset)
    }

    pub(super) fn generated_binder(&self) -> Option<&GeneratedSymbol> {
        match &self.variable {
            Some(Symbol::Generated(symbol)) if self.offset == BigInt::ZERO => Some(symbol),
            _ => None,
        }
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

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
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

impl IntegerBounds {
    /// Decide a comparison to zero only when every value in the
    /// enclosure agrees. This also works for one-sided and outer bounds.
    pub(super) fn decide_zero(&self, relation: Relation) -> Option<bool> {
        use std::cmp::Ordering::{Equal, Greater, Less};
        let floor = self.low.as_ref().map(|value| value.cmp(&BigInt::ZERO));
        let ceiling = self.high.as_ref().map(|value| value.cmp(&BigInt::ZERO));
        let equal = floor == Some(Equal) && ceiling == Some(Equal);
        let negative = ceiling == Some(Less);
        let positive = floor == Some(Greater);
        let nonnegative = matches!(floor, Some(Equal | Greater));
        let nonpositive = matches!(ceiling, Some(Equal | Less));
        let (yes, no) = match relation {
            Relation::Eq => (equal, positive || negative),
            Relation::Ne => (positive || negative, equal),
            Relation::Lt => (negative, nonnegative),
            Relation::Le => (nonpositive, positive),
            Relation::Gt => (positive, nonpositive),
            Relation::Ge => (nonnegative, negative),
        };
        match (yes, no) {
            (true, false) => Some(true),
            (false, true) => Some(false),
            _ => None,
        }
    }
}

type ConstraintEdge = (Option<Symbol>, Option<Symbol>, BigInt);

/// Persistent edge ancestry makes a split or recorded snapshot share all
/// previous constraints. Adding a guard stores only its own arc(s), not a
/// clone of every BigInt weight and symbolic identity in the path.
#[derive(Clone, Default)]
struct ConstraintLog {
    tail: Option<Arc<ConstraintNode>>,
    size: usize,
}

struct ConstraintNode {
    prior: Option<Arc<ConstraintNode>>,
    edge: ConstraintEdge,
}

impl ConstraintLog {
    fn push(&mut self, edge: ConstraintEdge) {
        self.tail = Some(Arc::new(ConstraintNode { prior: self.tail.take(), edge }));
        self.size += 1;
    }

    fn iter(&self) -> impl Iterator<Item = &ConstraintEdge> {
        std::iter::successors(self.tail.as_deref(), |node| node.prior.as_deref()).map(|node| &node.edge)
    }

    fn shared_prefix_len(&self, other: &Self) -> usize {
        let (mut left, mut right) = (self.tail.as_deref(), other.tail.as_deref());
        let (mut a, mut b) = (self.size, other.size);
        while a > b {
            left = left.and_then(|node| node.prior.as_deref());
            a -= 1;
        }
        while b > a {
            right = right.and_then(|node| node.prior.as_deref());
            b -= 1;
        }
        while let (Some(x), Some(y)) = (left, right) {
            if std::ptr::eq(x, y) { return a; }
            left = x.prior.as_deref();
            right = y.prior.as_deref();
            a -= 1;
        }
        0
    }
}

impl std::fmt::Debug for ConstraintLog {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl FromIterator<ConstraintEdge> for ConstraintLog {
    fn from_iter<I: IntoIterator<Item = ConstraintEdge>>(iter: I) -> Self {
        let mut edges = Self::default();
        for edge in iter { edges.push(edge); }
        edges
    }
}

impl Drop for ConstraintLog {
    fn drop(&mut self) {
        // Long unshared chains must not recurse through the host stack.
        let mut pending = self.tail.take();
        while let Some(node) = pending.take() {
            if let Some(mut owned) = Arc::into_inner(node) { pending = owned.prior.take(); }
        }
    }
}

/// Conjunction of x - y <= c edges. None is a distinguished constant zero.
/// No depth/work quota is used; negative-cycle detection terminates in at
/// most the number of vertices on each finite conjunction.
#[derive(Clone, Debug, Default)]
pub struct IntegerSpace {
    edges: ConstraintLog,
}

impl IntegerSpace {
    fn add_constraint(&mut self, from: Option<Symbol>, to: Option<Symbol>, limit: BigInt) -> bool {
        if from == to { return limit >= BigInt::ZERO; }
        // A newly inserted edge closes a negative cycle exactly when
        // its reverse path was already shorter than the negated edge.
        // There is no need to validate unrelated components of the graph.
        if self.shortest(&to, &from).is_some_and(|back| back + &limit < BigInt::ZERO) {
            return false;
        }
        if !self.shortest(&from, &to).is_some_and(|before| before <= limit) {
            self.edges.push((from, to, limit));
        }
        true
    }

    fn le(&mut self, left: &Term, right: &Term, strict: bool) -> bool {
        let limit = &right.offset - &left.offset - BigInt::from(u8::from(strict));
        self.add_constraint(right.variable.clone(), left.variable.clone(), limit)
    }

    /// Conditions describe branches. Disequality creates two alternatives;
    /// infeasible branches are retained neither in the graph nor at callers.
    pub fn refine(&self, terms: &Difference, relation: Relation) -> Vec<Self> {
        let Difference { left, right } = terms;
        let mut one = self.clone();
        let feasible = match relation {
            Relation::Le => one.le(left, right, false),
            Relation::Lt => one.le(left, right, true),
            Relation::Ge => one.le(right, left, false),
            Relation::Gt => one.le(right, left, true),
            Relation::Eq => one.le(left, right, false) && one.le(right, left, false),
            Relation::Ne => {
                let mut two = self.clone();
                let before = one.le(left, right, true).then_some(one);
                let after = two.le(right, left, true).then_some(two);
                return [before, after].into_iter().flatten().collect();
            }
        };
        feasible.then_some(one).into_iter().collect()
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
        let prefix = self.edges.shared_prefix_len(&other.edges);
        if prefix == other.edges.size { return Some(self.clone()); }
        if prefix == self.edges.size { return Some(other.clone()); }
        let mut result = self.clone();
        let mut present = self.edges.iter().collect::<std::collections::BTreeSet<_>>();
        let additions = other.edges.iter().take(other.edges.size - prefix).collect::<Vec<_>>();
        for edge in additions.into_iter().rev() {
            if present.insert(edge) { result.edges.push(edge.clone()); }
        }
        result.is_feasible().then_some(result)
    }

    /// Every constraint in this conjunction follows from the other space.
    pub(crate) fn covers(&self, other: &Self) -> bool {
        let prefix = self.edges.shared_prefix_len(&other.edges);
        self.edges.iter().take(self.edges.size - prefix).all(|(from, to, weight)| {
            other.shortest(from, to).is_some_and(|minimum| &minimum <= weight)
        })
    }

    /// Each result rejects the first failed atom of the given disjunct,
    /// so results are disjoint and retain every remaining valuation.
    pub(crate) fn subtract(&self, removed: &Self) -> Vec<Self> {
        let mut still_matching = self.clone();
        let mut residual = Vec::new();
        let prefix = self.edges.shared_prefix_len(&removed.edges);
        // Preserve the original oldest-first atom order, without cloning weights.
        let removed_suffix = removed.edges.iter().take(removed.edges.size - prefix).collect::<Vec<_>>();
        for (from, to, weight) in removed_suffix.into_iter().rev() {
            if still_matching.shortest(from, to).is_some_and(|bound| &bound <= weight) {
                continue;
            }
            let mut not_this_atom = still_matching.clone();
            // Not (to - from <= weight) is (from - to <= -weight - 1).
            if not_this_atom.add_constraint(to.clone(), from.clone(), -weight - 1) {
                residual.push(not_this_atom);
            }
            if !still_matching.add_constraint(from.clone(), to.clone(), weight.clone()) { break; }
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
        if !self.edges.iter().any(|(from, to, _)| *from == removed || *to == removed) {
            return Some(self.clone());
        }
        let mut incoming = Vec::new();
        let mut outgoing = Vec::new();
        let mut projected = BTreeMap::new();
        let mut retain = |from: Option<Symbol>, to: Option<Symbol>, bound: BigInt| {
            if from == to { return; } // This space is already feasible.
            projected.entry((from, to)).and_modify(|old: &mut BigInt| {
                if bound < *old { *old = bound.clone(); }
            }).or_insert(bound);
        };
        for (from, to, weight) in self.edges.iter() {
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

    pub(super) fn mentions_generated_input(&self, mut select: impl FnMut(&GeneratedSymbol) -> bool) -> bool {
        self.edges.iter().any(|(from, to, _)| [from, to].into_iter().any(|name| matches!(
            name, Some(Symbol::Generated(symbol)) if select(symbol)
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

    pub(super) fn difference_floor(&self, difference: &Difference) -> Option<BigInt> {
        let Difference { left, right } = difference;
        let offset = &left.offset - &right.offset;
        if left.variable == right.variable { return Some(offset); }
        self.shortest(&left.variable, &right.variable).map(|edge| offset - edge)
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
        let mut distance = BTreeMap::from([(source, BigInt::ZERO)]);
        // A shortest path in this feasible graph never needs more edges
        // than the graph has. This number is an input property, not a quota.
        for _ in 0..self.edges.size {
            let mut changed = false;
            for (from, to, weight) in self.edges.iter() {
                if let Some(current) = distance.get(from) {
                    let next = current + weight;
                    if distance.get(to).is_none_or(|old| &next < old) {
                        distance.insert(to, next);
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
            for (from, to, weight) in self.edges.iter() {
                let next = &distances[&from] + weight;
                if next < distances[&to] {
                    distances.insert(to, next);
                    changed = true;
                }
            }
            if !changed { return true; }
        }
        self.edges.size == 0
    }
}

// Integer Newton iteration from a power-of-two upper bound. Work is
// determined by the actual numerator width, not its number of values.
pub(super) fn floor_square_root(value: &BigInt) -> BigInt {
    debug_assert!(value >= &BigInt::ZERO);
    let value = value.magnitude();
    if value == &BigUint::ZERO { return BigInt::ZERO; }
    let mut bound = BigUint::from(1_u8) << value.bits().div_ceil(2);
    loop {
        let next = (&bound + value / &bound) >> 1_u8;
        if next >= bound { return BigInt::from(bound); }
        bound = next;
    }
}

/// Euclidean GCD of nonnegative exact quantities.
pub(super) fn nonnegative_gcd(mut left: BigInt, mut right: BigInt) -> BigInt {
    while right != BigInt::ZERO {
        let next = &left % &right;
        left = right;
        right = next;
    }
    left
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

    #[test]
    fn a_fork_shares_every_preceding_constraint_and_stores_only_the_new_edge() {
        let x = name(0);
        let y = name(1);
        let common = IntegerSpace::default().within(&x, 0, 1000).unwrap().within(&y, 0, 1000).unwrap();
        let [left, right]: [IntegerSpace; 2] = common.refine(&Difference::new(x.clone(), y.clone()), Relation::Ne)
            .try_into().ok().expect("both unequal orders");
        assert_eq!(left.edges.shared_prefix_len(&right.edges), common.edges.size);
        assert_eq!(left.edges.size, common.edges.size + 1);
        assert_eq!(right.edges.size, common.edges.size + 1);
        assert!(left.intersection(&right).is_none());
        let rest = common.subtract(&left).remove(0).subtract(&right).remove(0);
        assert!(rest.entails(&Difference::new(x, y), Relation::Eq));
    }

}
