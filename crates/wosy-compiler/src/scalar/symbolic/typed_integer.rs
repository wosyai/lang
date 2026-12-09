//! Range selection from resolved primitive types. Mathematical relations
//! may be substituted for language arithmetic only under a no-wrap fact.

use super::{Condition, ConditionFact, Difference, PathCondition, Relation, Term, Variable};
use super::super::SemanticPrimitive;
use num_bigint::BigInt;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IntegerType {
    pub(crate) low: BigInt,
    pub(crate) high: BigInt,
}

impl IntegerType {
    pub fn from_primitive(primitive: SemanticPrimitive) -> Option<Self> {
        use SemanticPrimitive::*;
        let (bits, signed): (usize, bool) = match primitive {
            I8 => (8, true), I16 => (16, true), I32 => (32, true),
            I64 => (64, true), I128 => (128, true),
            U8 => (8, false), U16 => (16, false), U32 => (32, false),
            U64 => (64, false), U128 => (128, false),
            Unit | Bool | F32 | F64 | Char | ArtifactId | StorageRegion => return None,
        };
        let one = BigInt::from(1);
        let limit = &one << (if signed { bits - 1 } else { bits });
        let low = if signed { -&limit } else { 0.into() };
        Some(Self { low, high: limit - one })
    }

    pub fn low(&self) -> &BigInt { &self.low }
    pub fn high(&self) -> &BigInt { &self.high }

    pub fn constrain_input(&self, path: &PathCondition, name: Variable) -> Option<(PathCondition, Term)> {
        let term = Term::variable(name);
        let path = path.constrain_integer(&term, self.low.clone(), self.high.clone())?;
        Some((path, term))
    }

    /// Construct an affine translation only if all relevant states establish
    /// that it preserves the machine result. None requests the exact or
    /// refined implementation of the operation; it is not an input value.
    pub fn translate_without_wrap(
        &self, path: &PathCondition, term: &Term, displacement: impl Into<BigInt>,
    ) -> Option<Term> {
        let outcome = term.translate(displacement);
        let in_range = Condition::And(
            Box::new(Condition::Compare(
                Difference::new(outcome.clone(), Term::constant(self.low.clone())), Relation::Ge,
            )),
            Box::new(Condition::Compare(
                Difference::new(outcome.clone(), Term::constant(self.high.clone())), Relation::Le,
            )),
        );
        (path.fact(&in_range) == ConditionFact::AlwaysTrue).then_some(outcome)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn same_translation_is_justified_only_inside_its_machine_domain() {
        let ty = IntegerType::from_primitive(SemanticPrimitive::U8).unwrap();
        let base = PathCondition::default();
        let (path, a) = ty.constrain_input(&base, Variable(0)).unwrap();
        assert!(ty.translate_without_wrap(&path, &a, 1).is_none());
        let guard = Condition::Compare(Difference::new(a.clone(), Term::constant(255)), Relation::Lt);
        let path = path.refine(&guard, true).remove(0);
        assert!(ty.translate_without_wrap(&path, &a, 1).is_some());
    }
}
