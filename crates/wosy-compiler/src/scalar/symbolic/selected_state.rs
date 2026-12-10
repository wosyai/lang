//! Export only the typed values an authored `.files` state selected.
//! Observation does not serialize or write files, and never attaches unrelated
//! compiler metadata or a replay to a user-selected state.

use super::{ConditionFact, FiniteOrder, PathCondition, PreparedExecution, Term, Value};
use super::super::{
    SemanticDefinition, SemanticLookup, SemanticNominalId, SemanticNominalKind, SemanticPrimitive, SemanticType,
};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IntegerInterval {
    pub low: BigInt,
    pub high: BigInt,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SelectedValue {
    Unit,
    Boolean(ConditionFact),
    Char(Vec<char>),
    Float32(Vec<u32>),
    Float64(Vec<u64>),
    FiniteScalar { order: FiniteOrder, intervals: Vec<IntegerInterval> },
    Text(Vec<String>),
    Enumeration(Vec<SelectedVariant>),
    /// Ordered, non-overlapping intervals. A singleton is exact and
    /// separated intervals preserve alternatives across disjunctive paths.
    Integer(Vec<IntegerInterval>),
    Record(Vec<(String, SelectedState)>),
    Array(Vec<SelectedState>),
    /// An address is not a runtime integer or a diagnostic payload. Retain
    /// the established null alternatives without publishing cell identities.
    Pointer { null: bool, address: bool },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedVariant {
    pub name: String,
    pub payload: Vec<SelectedState>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedState {
    pub ty: SemanticType,
    pub value: SelectedValue,
}

impl PreparedExecution<'_> {
    /// Observe a single explicit typed selection over its feasible values.
    /// An empty or unfinished selection is not an exported state.
    pub fn select_state(&mut self, ty: &SemanticType, values: &[(PathCondition, Value)])
        -> Option<SelectedState>
    {
        if values.is_empty() { return None; }
        let known = match ty {
            SemanticType::Primitive(SemanticPrimitive::Unit) => {
                if values.iter().any(|(_, value)| !matches!(value, Value::Unit)) { return None; }
                SelectedValue::Unit
            }
            SemanticType::Primitive(SemanticPrimitive::Bool) => {
                let mut yes = false;
                let mut no = false;
                for (path, value) in values {
                    match path.fact(value.as_bool()?) {
                        ConditionFact::AlwaysTrue => yes = true,
                        ConditionFact::AlwaysFalse => no = true,
                        ConditionFact::BothPossible => { yes = true; no = true; }
                    }
                }
                SelectedValue::Boolean(match (yes, no) {
                    (true, false) => ConditionFact::AlwaysTrue,
                    (false, true) => ConditionFact::AlwaysFalse,
                    _ => ConditionFact::BothPossible,
                })
            }
            SemanticType::Primitive(primitive) if super::IntegerType::from_primitive(*primitive).is_some() => {
                let mut intervals = Vec::with_capacity(values.len());
                for (path, value) in values {
                    let bounds = super::pure::integer_bounds(path, value)?;
                    intervals.push(IntegerInterval { low: bounds.low?, high: bounds.high? });
                }
                SelectedValue::Integer(disjoint(intervals))
            }
            SemanticType::Primitive(SemanticPrimitive::Char) => {
                if let Some(exact) = unique(values, |value| match value { Value::Char(ch) => Some(*ch), _ => None }) {
                    SelectedValue::Char(exact)
                } else { select_ranked(FiniteOrder::Char, values)? }
            }
            SemanticType::Primitive(SemanticPrimitive::F32) => {
                if let Some(exact) = unique(values, |value| match value { Value::Float32(bits) => Some(*bits), _ => None }) {
                    SelectedValue::Float32(exact)
                } else { select_ranked(FiniteOrder::F32, values)? }
            }
            SemanticType::Primitive(SemanticPrimitive::F64) => {
                if let Some(exact) = unique(values, |value| match value { Value::Float64(bits) => Some(*bits), _ => None }) {
                    SelectedValue::Float64(exact)
                } else { select_ranked(FiniteOrder::F64, values)? }
            }
            SemanticType::Enum { module, name } => {
                let owner = SemanticNominalId { module: module.clone(), name: name.clone(), kind: SemanticNominalKind::Enum };
                let SemanticLookup::Found(SemanticDefinition::Enum { variants, .. }) =
                    self.nominal_definition(&owner) else { return None; };
                let mut seen = BTreeMap::<_, Vec<_>>::new();
                for (path, value) in values {
                    let Value::Enumeration(value) = value else { return None; };
                    if value.owner != owner { return None; }
                    seen.entry(value.tag).or_default().push((path, &value.payload));
                }
                let mut selected = Vec::with_capacity(seen.len());
                for (tag, instances) in seen {
                    let variant = variants.iter().find(|row| row.tag == tag)?;
                    if instances.iter().any(|(_, payload)| payload.len() != variant.payload.len()) { return None; }
                    let mut payload = Vec::with_capacity(variant.payload.len());
                    for (position, ty) in variant.payload.iter().enumerate() {
                        let candidates = instances.iter().map(|(path, payload)|
                            ((*path).clone(), payload[position].clone())).collect::<Vec<_>>();
                        payload.push(self.select_state(ty, &candidates)?);
                    }
                    selected.push(SelectedVariant { name: variant.name.clone(), payload });
                }
                SelectedValue::Enumeration(selected)
            }
            SemanticType::Struct { module, name } if module.package == "std" && name == "utf8"
                && values.iter().all(|(_, value)| matches!(value, Value::Text(_))) =>
            {
                SelectedValue::Text(unique(values, |value| match value {
                    Value::Text(text) => Some(text.to_string()), _ => None,
                })?)
            }
            SemanticType::Struct { module, name } => {
                let owner = SemanticNominalId { module: module.clone(), name: name.clone(), kind: SemanticNominalKind::Struct };
                let SemanticLookup::Found(SemanticDefinition::Struct { fields, .. }) =
                    self.nominal_definition(&owner) else { return None; };
                let mut selected = Vec::with_capacity(fields.len());
                for field in fields {
                    let candidates = values.iter().map(|(path, value)| {
                        let Value::Record(record) = value else { return None; };
                        Some((path.clone(), record.field(&owner, &field.name)?.clone()))
                    }).collect::<Option<Vec<_>>>()?;
                    selected.push((field.name, self.select_state(&field.ty, &candidates)?));
                }
                SelectedValue::Record(selected)
            }
            SemanticType::RawPointer(_) | SemanticType::CheckedReference { .. } => {
                let mut null = false;
                let mut address = false;
                for (_, value) in values {
                    match value {
                        Value::Null if matches!(ty, SemanticType::RawPointer(_)) => null = true,
                        Value::Place(place) if place.has_address() => address = true,
                        _ => return None, // No checked address fact, no invented value.
                    }
                }
                SelectedValue::Pointer { null, address }
            }
            SemanticType::Array { element, length } => {
                let mut arrays = Vec::with_capacity(values.len());
                for (path, value) in values {
                    let Value::Array(array) = value else { return None; };
                    if u64::try_from(array.authored_length()).ok()? != *length { return None; }
                    arrays.push((path, array));
                }
                let authored_length = arrays.first()?.1.authored_length();
                let mut selected = Vec::with_capacity(authored_length);
                for index in 0..authored_length {
                    let index = Term::constant(index);
                    let mut candidates = Vec::new();
                    for (path, array) in &arrays {
                        let selected = array.project(path, &index);
                        if !selected.outside.is_empty() { return None; }
                        candidates.extend(selected.values);
                    }
                    selected.push(self.select_state(element, &candidates)?);
                }
                SelectedValue::Array(selected)
            }
            _ => return None,
        };
        Some(SelectedState { ty: ty.clone(), value: known })
    }
}

fn select_ranked(order: FiniteOrder, values: &[(PathCondition, Value)]) -> Option<SelectedValue> {
    let intervals = values.iter().map(|(path, value)| {
        let (actual, rank) = FiniteOrder::observe(value)?;
        if actual != order { return None; }
        let bounds = path.integers().bounds(&rank);
        Some(IntegerInterval { low: bounds.low?, high: bounds.high? })
    }).collect::<Option<Vec<_>>>()?;
    Some(SelectedValue::FiniteScalar { order, intervals: disjoint(intervals) })
}

fn unique<T: Ord>(values: &[(PathCondition, Value)], mut pick: impl FnMut(&Value) -> Option<T>) -> Option<Vec<T>> {
    Some(values.iter().map(|(_, value)| pick(value)).collect::<Option<BTreeSet<_>>>()?.into_iter().collect())
}

fn disjoint(mut values: Vec<IntegerInterval>) -> Vec<IntegerInterval> {
    values.sort_unstable_by(|a, b| a.low.cmp(&b.low).then(a.high.cmp(&b.high)));
    let mut result: Vec<IntegerInterval> = Vec::new();
    for value in values {
        if let Some(tail) = result.last_mut().filter(|tail| value.low <= &tail.high + 1) {
            if value.high > tail.high { tail.high = value.high; }
        } else {
            result.push(value);
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retain_holes_in_the_integer_projection_without_enumerating_points() {
        let interval = |low: i32, high: i32| IntegerInterval { low: low.into(), high: high.into() };
        assert_eq!(disjoint(vec![interval(3, 5), interval(-1, 1), interval(15, 16), interval(6, 8)]),
            [interval(-1, 1), interval(3, 8), interval(15, 16)]);
    }
}
