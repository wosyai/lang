//! Exact integer difference constraints on mathematical integers. Typed
//! operations must prove they do not wrap before creating affine terms.

use num_bigint::BigInt;

/// Root/activation-local SSA identity. The engine allocates one name per
/// symbolic value rather than using a source ordinal as a dynamic identity.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct Variable(pub u64);

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Term {
    variable: Option<Variable>,
    offset: BigInt,
}

impl Term {
    pub fn constant(value: impl Into<BigInt>) -> Self {
        Self { variable: None, offset: value.into() }
    }

    pub fn variable(variable: Variable) -> Self {
        Self { variable: Some(variable), offset: 0.into() }
    }

    pub fn exact_constant(&self) -> Option<&BigInt> {
        self.variable.is_none().then_some(&self.offset)
    }

    /// Valid only once a caller has established mathematical addition, or for
    /// internal comparison terms which are not language numeric operations.
    pub fn translate(&self, offset: impl Into<BigInt>) -> Self {
        Self { variable: self.variable, offset: &self.offset + offset.into() }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Difference {
    pub left: Term,
    pub right: Term,
}

impl Difference {
    pub fn new(left: Term, right: Term) -> Self { Self { left, right } }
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

/// Conjunction of x - y <= c edges. None is a distinguished constant zero.
/// No depth/work quota is used; negative-cycle detection terminates in at
/// most the number of vertices on each finite conjunction.
#[derive(Clone, Debug, Default)]
pub struct IntegerSpace {
    edges: Vec<(Option<Variable>, Option<Variable>, BigInt)>,
}

impl IntegerSpace {
    fn le(&mut self, left: &Term, right: &Term, strict: bool) {
        let limit = &right.offset - &left.offset - BigInt::from(u8::from(strict));
        self.edges.push((right.variable, left.variable, limit));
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

    pub fn is_feasible(&self) -> bool {
        use std::collections::BTreeMap;
        let zero = BigInt::from(0);
        let mut distances: BTreeMap<_, _> = self.edges.iter().flat_map(|(from, to, _)| [*from, *to])
            .map(|node| (node, zero.clone())).collect();
        for _ in 0..distances.len() {
            let mut changed = false;
            for (from, to, weight) in &self.edges {
                let next = &distances[from] + weight;
                if next < distances[to] {
                    distances.insert(*to, next);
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
