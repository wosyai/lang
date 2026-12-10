//! Lossless finite orders for Unicode scalar values and IEEE finite floats.
//! Every representable value has an ordered rank; there is no enumeration,
//! and the two IEEE zeros keep distinct bits but compare equal.

use super::{Condition, Difference, GeneratedSymbol, PathCondition, Relation, Term, Value};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FiniteOrder { Char, F32, F64 }

impl FiniteOrder {
    pub(super) fn domain(self) -> (u64, u64) {
        match self {
            Self::Char => (0, 0x10_f7ff),
            Self::F32 => (0x0080_0000, 0xff7f_ffff),
            Self::F64 => (0x0010_0000_0000_0000, 0xffef_ffff_ffff_ffff),
        }
    }

    pub(super) fn bind(self, path: &PathCondition, symbol: GeneratedSymbol) -> Option<(PathCondition, Value)> {
        let term = Term::generated(symbol);
        let (low, high) = self.domain();
        Some((path.constrain_integer(&term, low, high)?, Value::OrderedScalar { order: self, rank: term }))
    }

    pub(super) fn observe(value: &Value) -> Option<(Self, Term)> {
        let (order, rank) = match value {
            Value::OrderedScalar { order, rank } => return Some((*order, rank.clone())),
            Value::Char(ch) => {
                let bits = *ch as u32;
                (Self::Char, u64::from(if bits > 0xdfff { bits - 0x800 } else { bits }))
            },
            Value::Float32(bits) if f32::from_bits(*bits).is_finite() => (Self::F32,
                u64::from(if bits & 0x8000_0000 == 0 { bits ^ 0x8000_0000 } else { !bits })),
            Value::Float64(bits) if f64::from_bits(*bits).is_finite() => (Self::F64,
                if bits & 0x8000_0000_0000_0000 == 0 { bits ^ 0x8000_0000_0000_0000 } else { !bits }),
            _ => return None,
        };
        Some((order, Term::constant(rank)))
    }

    pub(super) fn value_at(self, rank: u64) -> Option<Value> {
        let (first, last) = self.domain();
        if rank < first || rank > last { return None; }
        Some(match self {
            Self::Char => {
                let rank = u32::try_from(rank).ok()?;
                Value::Char(char::from_u32(if rank >= 0xd800 { rank + 0x800 } else { rank })?)
            }
            Self::F32 => {
                let rank = u32::try_from(rank).ok()?;
                Value::Float32(if rank & 0x8000_0000 != 0 { rank ^ 0x8000_0000 } else { !rank })
            }
            Self::F64 =>
                Value::Float64(if rank & 0x8000_0000_0000_0000 != 0 { rank ^ 0x8000_0000_0000_0000 } else { !rank }),
        })
    }

    pub(super) fn compare(left: &Value, right: &Value, relation: Relation) -> Option<Condition> {
        let (order, left) = Self::observe(left)?;
        let (right_order, right) = Self::observe(right)?;
        if order != right_order { return None; }
        let raw = |relation| Condition::Compare(Difference::new(left.clone(), right.clone()), relation);
        let zero = match order {
            Self::Char => return Some(raw(relation)),
            Self::F32 => 0x8000_0000_u64,
            Self::F64 => 0x8000_0000_0000_0000_u64,
        };
        let and = |a, b| Condition::And(Box::new(a), Box::new(b));
        let or = |a, b| Condition::Or(Box::new(a), Box::new(b));
        let both_zero = and(
            Condition::Compare(Difference::new(left.clone(), Term::constant(zero - 1)), Relation::Ge),
            Condition::Compare(Difference::new(left.clone(), Term::constant(zero)), Relation::Le),
        );
        let both_zero = and(both_zero, and(
            Condition::Compare(Difference::new(right.clone(), Term::constant(zero - 1)), Relation::Ge),
            Condition::Compare(Difference::new(right.clone(), Term::constant(zero)), Relation::Le),
        ));
        Some(match relation {
            Relation::Eq => or(raw(Relation::Eq), both_zero),
            Relation::Ne => Condition::Not(Box::new(or(raw(Relation::Eq), both_zero))),
            Relation::Lt | Relation::Gt => and(raw(relation), Condition::Not(Box::new(both_zero))),
            Relation::Le | Relation::Ge => or(raw(relation), both_zero),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symbolic::EvaluationIds;
    use crate::symbolic::ConditionFact;

    #[test]
    fn comparison_refines_but_does_not_destroy_signed_zero_bits() {
        let mut ids = EvaluationIds::default();
        let (base, value) = FiniteOrder::F64.bind(&PathCondition::default(), ids.next()).unwrap();
        let negative_zero = Value::Float64((-0.0f64).to_bits());
        let positive_zero = Value::Float64(0.0f64.to_bits());
        assert_eq!(base.fact(&FiniteOrder::compare(&negative_zero, &positive_zero, Relation::Eq).unwrap()),
            ConditionFact::AlwaysTrue);
        let equal = FiniteOrder::compare(&value, &positive_zero, Relation::Eq).unwrap();
        let left = FiniteOrder::compare(&value, &negative_zero, Relation::Lt).unwrap();
        let (_, rank) = FiniteOrder::observe(&value).unwrap();
        let zero_ranks = base.refine(&equal, true).into_iter().map(|path| {
            assert_eq!(path.fact(&left), ConditionFact::AlwaysFalse);
            let bounds = path.integers().bounds(&rank);
            (u64::try_from(bounds.low.unwrap()).unwrap(), u64::try_from(bounds.high.unwrap()).unwrap())
        }).collect::<Vec<_>>();
        let minus = 0x7fff_ffff_ffff_ffff;
        let plus = 0x8000_0000_0000_0000;
        assert!(zero_ranks.iter().any(|(a,b)| *a <= minus && minus <= *b));
        assert!(zero_ranks.iter().any(|(a,b)| *a <= plus && plus <= *b));
        assert!(matches!(FiniteOrder::F64.value_at(minus), Some(Value::Float64(bits)) if bits != 0));
        assert!(matches!(FiniteOrder::F64.value_at(plus), Some(Value::Float64(0))));
    }

    #[test]
    fn ordered_scalar_witness_can_be_projected_without_leaving_a_rank_input() {
        let mut ids = EvaluationIds::default();
        let before = ids.input_boundary();
        let (path, witness) = FiniteOrder::F32.bind(&PathCondition::default(), ids.next()).unwrap();
        let bounds = FiniteOrder::compare(&witness, &Value::Float32(2.0f32.to_bits()), Relation::Gt).unwrap();
        let paths = path.refine(&bounds, true);
        assert!(!paths.is_empty());
        for path in paths {
            let projected = path.project_input_out(&witness).unwrap();
            assert!(!projected.mentions_input_since(&before));
        }
    }

    #[test]
    fn char_rank_has_no_surrogate_values() {
        assert!(matches!(FiniteOrder::Char.value_at(0xd7ff), Some(Value::Char('\u{d7ff}'))));
        assert!(matches!(FiniteOrder::Char.value_at(0xd800), Some(Value::Char('\u{e000}'))));
        assert!(matches!(FiniteOrder::Char.value_at(0x10_f7ff), Some(Value::Char('\u{10ffff}'))));
        assert!(FiniteOrder::Char.value_at(0x10_f800).is_none());
    }
}
