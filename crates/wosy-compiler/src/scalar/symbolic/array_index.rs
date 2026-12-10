//! A typed, already evaluated integer coordinate. Structural equality is
//! useful for keys; alias decisions instead use the exact comparison below.

use num_bigint::BigInt;
use std::sync::Arc;
use super::{Condition, Difference, InputBoundary, IntegerBounds, IntegerQuotient, MachineResidue, PathCondition, Relation, ScaledInteger, Term, Value};

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum ArrayIndex {
    Direct(Term),
    Relative(Difference),
    Strided(ScaledInteger),
    Quotient(IntegerQuotient),
    Modular(MachineResidue),
    Reciprocal(Arc<super::ReciprocalQuotient>),
    Multiple(Arc<super::DivisorMultiple>),
}

impl From<Term> for ArrayIndex {
    fn from(term: Term) -> Self { Self::Direct(term) }
}

impl ArrayIndex {
    pub(super) fn observed(path: &PathCondition, value: &Value) -> Option<Self> {
        if let Some(term) = super::pure::coordinate_term(path, value) { return Some(Self::Direct(term)); }
        match value {
            Value::IntegerDifference(difference) => Some(Self::Relative(difference.clone())),
            Value::ScaledInteger(strided) => Some(Self::Strided(strided.clone())),
            Value::IntegerQuotient(quotient) => Some(Self::Quotient(quotient.clone())),
            Value::MachineResidue(value) => Some(Self::Modular(value.clone())),
            Value::ReciprocalQuotient(value) => Some(Self::Reciprocal(Arc::clone(value))),
            Value::DivisorMultiple(value) => Some(Self::Multiple(Arc::clone(value))),
            _ => None,
        }
    }

    pub fn as_term(&self) -> Option<&Term> {
        match self { Self::Direct(term) => Some(term), _ => None }
    }

    pub fn value(&self) -> Value {
        match self {
            Self::Direct(term) => Value::Integer(term.clone()),
            Self::Relative(difference) => Value::IntegerDifference(difference.clone()),
            Self::Strided(strided) => Value::ScaledInteger(strided.clone()),
            Self::Quotient(quotient) => Value::IntegerQuotient(quotient.clone()),
            Self::Modular(value) => Value::MachineResidue(value.clone()),
            Self::Reciprocal(value) => Value::ReciprocalQuotient(Arc::clone(value)),
            Self::Multiple(value) => Value::DivisorMultiple(Arc::clone(value)),
        }
    }

    /// Mathematical byte extent, used only after the target-size guard.
    pub(super) fn byte_extent(&self, bytes_per_element: u64) -> Option<Value> {
        let (term, scale, bias) = match self {
            Self::Direct(term) => (Difference::new(term.clone(), Term::constant(0)),
                BigInt::from(bytes_per_element), BigInt::ZERO),
            Self::Relative(difference) => (difference.clone(), BigInt::from(bytes_per_element), BigInt::ZERO),
            Self::Strided(strided) => (strided.term.clone(), &strided.scale * bytes_per_element,
                &strided.bias * bytes_per_element),
            Self::Quotient(_) | Self::Modular(_) | Self::Reciprocal(_) | Self::Multiple(_) if bytes_per_element == 0 => return Some(Value::Integer(Term::constant(0))),
            Self::Quotient(value) => return value.scaled(&BigInt::from(bytes_per_element))
                .map(Value::IntegerQuotient),
            Self::Modular(value) => return value.affine_image(&BigInt::from(bytes_per_element), &BigInt::ZERO)
                .map(Value::MachineResidue),
            Self::Reciprocal(value) => return Some(Value::ReciprocalQuotient(Arc::new(
                value.affine_image(&BigInt::from(bytes_per_element), &BigInt::ZERO)?))),
            Self::Multiple(value) => return Some(Value::DivisorMultiple(Arc::new(
                value.affine_image(&BigInt::from(bytes_per_element), &BigInt::ZERO)?))),

        };
        Some(Value::ScaledInteger(ScaledInteger { term, scale, bias }))
    }

    pub fn bounds(&self, path: &PathCondition) -> IntegerBounds {
        match self {
            Self::Direct(term) => path.integers().bounds(term),
            Self::Relative(difference) => path.integers().difference_bounds(difference),
            Self::Strided(strided) => strided.bounds(path),
            Self::Quotient(quotient) => quotient.bounds(path),
            Self::Modular(value) => value.extrema(path).unwrap_or_else(|| value.bounds(path)),
            Self::Reciprocal(value) => value.bounds(path).unwrap_or(IntegerBounds { low: None, high: None }),
            Self::Multiple(value) => value.bounds(path).unwrap_or(IntegerBounds { low: None, high: None }),
        }
    }

    /// Prefer an entailed singleton to a possibly loose outer envelope.
    /// The cuts are exact predicates of the original occurrence; a real
    /// alternative immediately rules out one concrete coordinate.
    pub(super) fn singleton(&self, path: &PathCondition) -> Option<BigInt> {
        use super::ConditionFact::{AlwaysFalse, AlwaysTrue, BothPossible};
        let bounds = self.bounds(path);
        let (mut low, mut high) = (bounds.low?, bounds.high?);
        if low > high { return None; }
        if low < high {
            if let Some(exact) = self.against_constant(path, &low, Relation::Eq) {
                match path.fact(&exact) {
                    AlwaysTrue => return Some(low),
                    BothPossible => return None,
                    AlwaysFalse => low += 1_u8,
                }
            }
        }
        while low < high {
            let midpoint = &low + (&high - &low) / 2_u8;
            let predicate = self.against_constant(path, &midpoint, Relation::Le)?;
            match path.fact(&predicate) {
                AlwaysTrue => high = midpoint,
                AlwaysFalse => low = midpoint + 1_u8,
                BothPossible => return None,
            }
        }
        Some(low)
    }

    pub(super) fn condition(&self, path: &PathCondition, rhs: &Self, relation: Relation) -> Option<Condition> {
        if self == rhs {
            return Some(Condition::Constant(matches!(relation, Relation::Eq | Relation::Le | Relation::Ge)));
        }
        if let Some(point) = rhs.as_term().and_then(Term::exact_constant) {
            return self.against_constant(path, point, relation);
        }
        super::pure::integer_comparison(path, &self.value(), &rhs.value(), relation)
    }

    pub(super) fn against_constant(&self, path: &PathCondition, point: &BigInt, relation: Relation)
        -> Option<Condition>
    {
        Some(match self {
            Self::Direct(term) => Condition::Compare(
                Difference::new(term.clone(), Term::constant(point.clone())), relation),
            Self::Relative(difference) => Condition::Compare(difference.translate(-point), relation),
            Self::Strided(strided) => strided.compare_to(point, relation),
            Self::Quotient(quotient) => quotient.against_constant(point, relation),
            Self::Modular(value) => return super::pure::integer_comparison(path, &Value::MachineResidue(value.clone()),
                &Value::Integer(Term::constant(point.clone())), relation),
            Self::Reciprocal(value) => return value.compare_constant(path, point, relation),
            Self::Multiple(value) => return super::pure::integer_comparison(path, &Value::DivisorMultiple(value.clone()),
                &Value::Integer(Term::constant(point.clone())), relation),
        })
    }

    pub(super) fn bounded_by(&self, path: &PathCondition, upper: &BigInt) -> Option<Condition> {
        Some(Condition::And(
            Box::new(self.against_constant(path, &BigInt::ZERO, Relation::Ge)?),
            Box::new(self.against_constant(path, upper, Relation::Le)?),
        ))
    }

    pub(super) fn within(&self, path: &PathCondition, extent: &Term) -> Option<Condition> {
        self.within_extent(path, &extent.clone().into())
    }

    pub(super) fn within_extent(&self, path: &PathCondition, extent: &Self) -> Option<Condition> {
        Some(Condition::And(
            Box::new(self.against_constant(path, &BigInt::ZERO, Relation::Ge)?),
            Box::new(self.condition(path, extent, Relation::Lt)?),
        ))
    }

    pub(super) fn uses_preexisting_inputs(&self, boundary: &InputBoundary) -> bool {
        let difference = match self {
            Self::Direct(term) => return term.uses_preexisting_inputs(boundary),
            Self::Relative(difference) => difference,
            Self::Strided(strided) => &strided.term,
            Self::Quotient(quotient) => return quotient.uses_preexisting_inputs(boundary),
            Self::Modular(value) => return value.uses_preexisting_inputs(boundary),
            Self::Reciprocal(value) => return value.uses_preexisting_inputs(boundary),
            Self::Multiple(value) => return value.uses_preexisting_inputs(boundary),
        };
        difference.left.uses_preexisting_inputs(boundary) &&
            difference.right.uses_preexisting_inputs(boundary)
    }
}
