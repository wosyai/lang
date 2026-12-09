//! Typed scalar projection for an explicitly requested output. This does
//! not publish diagnostics, create witness files, or infer a requirement.

use super::{ConditionFact, IntegerBounds, PathCondition, Value};
use super::super::{SemanticPrimitive, SemanticType};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScalarPrecision {
    Boolean(ConditionFact),
    Integer(IntegerBounds),
    Unit,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedObservation {
    pub ty: SemanticType,
    pub known: ScalarPrecision,
}

pub fn observe_scalar(ty: &SemanticType, value: &Value, path: &PathCondition) -> Option<TypedObservation> {
    let SemanticType::Primitive(primitive) = ty else { return None; };
    let known = match (primitive, value) {
        (SemanticPrimitive::Unit, Value::Unit) => ScalarPrecision::Unit,
        (SemanticPrimitive::Bool, Value::Bool(formula)) => ScalarPrecision::Boolean(path.fact(formula)),
        (numeric, Value::Integer(term)) if super::IntegerType::from_primitive(*numeric).is_some() =>
            ScalarPrecision::Integer(path.integers().bounds(term)),
        _ => return None,
    };
    Some(TypedObservation { ty: ty.clone(), known })
}
