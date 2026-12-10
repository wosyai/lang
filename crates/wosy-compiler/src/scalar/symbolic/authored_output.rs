//! Materialize the author-selected output for a single structural failure.
//! This module never writes a file or renders internal solver/trace state.

use super::{AnalysisOperand, CellContent, ConditionFact, ContractFailure, IntegerInterval, PathCondition,
    FiniteOrder, PreparedExecution, SelectedState, SelectedValue, Term, Value};
use super::super::{SemanticDefinition, SemanticLookup, SemanticPrimitive, SemanticType};
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Number, Value as Json};
use std::{collections::BTreeSet, str::FromStr};

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct AuthoredCheckOutput {
    pub stdout: String,
    pub stderr: String,
    pub code: i32,
    pub files: Vec<AuthoredFile>,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct AuthoredFile {
    pub path: String,
    pub content: AuthoredFileContent,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub enum AuthoredFileContent {
    Text(String),
    State(Json),
}

#[derive(Debug, Eq, PartialEq)]
pub enum AuthoredOutputError {
    Empty,
    MismatchedStructuralPath,
    MismatchedPreparedSnapshot,
    NonConcrete(&'static str),
    InvalidShape,
    DuplicatePath(String),
    StateNotRefined,
}

type Values<'a> = Vec<(PathCondition, AnalysisOperand, &'a super::PlaceObservations)>;

impl PreparedExecution<'_> {
    pub fn materialize_authored_output(&mut self, witnesses: &[&ContractFailure])
        -> Result<AuthoredCheckOutput, AuthoredOutputError>
    {
        self.materialize_authored_output_for_counts(witnesses, None)
    }

    pub(super) fn materialize_authored_output_for_counts(
        &mut self, witnesses: &[&ContractFailure], chosen: Option<&[num_bigint::BigInt]>,
    ) -> Result<AuthoredCheckOutput, AuthoredOutputError> {
        use AuthoredOutputError as Error;
        let first = witnesses.first().ok_or(Error::Empty)?;
        let inferred;
        let counts = if let Some(chosen) = chosen { chosen } else {
            inferred = first.trace.exact_repetition_counts(&first.path).ok_or(Error::StateNotRefined)?;
            &inferred
        };
        for witness in witnesses {
            if witness.root != first.root || witness.occurrence != first.occurrence
                || witness.kind != first.kind || !witness.trace.same_structure(&first.trace)
            { return Err(Error::MismatchedStructuralPath); }
            if chosen.is_none() {
                let other = witness.trace.exact_repetition_counts(&witness.path).ok_or(Error::StateNotRefined)?;
                if counts != other { return Err(Error::MismatchedStructuralPath); }
            } else if !witness.trace.proves_repetition_counts(&witness.path, counts) {
                return Err(Error::StateNotRefined);
            }
        }
        let values: Values<'_> = witnesses.iter().map(|w| (w.path.clone(), w.output.clone(), &w.observations)).collect();
        let stdout = singleton_text(&self.named(&values, "stdout")?, "stdout")?;
        let stderr = singleton_text(&self.named(&values, "stderr")?, "stderr")?;
        let codes = self.named(&values, "code")?;
        let code = singleton(&codes, |path, operand| {
            i32::try_from(super::pure::exact_integer_value(path, &operand.value)?).ok()
        }).ok_or(Error::NonConcrete("code"))?;
        let sources = self.named(&values, "files")?;
        let len = list_length(&sources)?;
        let mut paths = BTreeSet::new();
        let mut files = Vec::with_capacity(len);
        for index in 0..len {
            let candidates = list_item(&sources, index)?;
            let path = singleton_text(&self.named(&candidates, "path")?, "path")?;
            if !paths.insert(path.clone()) { return Err(Error::DuplicatePath(path)); }
            let content = match (self.named(&candidates, "text"), self.named(&candidates, "state")) {
                (Ok(text), Err(Error::InvalidShape)) =>
                    AuthoredFileContent::Text(singleton_text(&text, "text")?),
                (Err(Error::InvalidShape), Ok(state)) =>
                    AuthoredFileContent::State(self.authored_state(&state)?),
                _ => return Err(Error::InvalidShape),
            };
            files.push(AuthoredFile { path, content });
        }
        Ok(AuthoredCheckOutput { stdout, stderr, code, files })
    }

    fn authored_state(&mut self, values: &Values<'_>) -> Result<Json, AuthoredOutputError> {
        use AuthoredOutputError as Error;
        let (_, first, _) = values.first().ok_or(Error::Empty)?;
        match &first.value {
            Value::Text(_) if first.ty == SemanticType::Primitive(SemanticPrimitive::Unit) => {
                // Intrinsic source fields are diagnostic UTF-8, not values
                // of a normal program type. Unit is only their carrier in
                // the prepared Check containers, not their published type.
                if values.iter().any(|(_, operand, _)| operand.ty != first.ty
                    || !matches!(operand.value, Value::Text(_))) { return Err(Error::InvalidShape); }
                Ok(json!({ "type": { "kind": "utf8" }, "value": singleton_text(values, "source text")? }))
            }
            Value::AnalysisRecord(fields) => {
                let mut output = Map::new();
                for (name, _) in fields.iter() {
                    let field = self.named(values, name)?;
                    output.insert(name.clone(), self.authored_state(&field)?);
                }
                if values.iter().any(|(_, operand, _)| !matches!(&operand.value,
                    Value::AnalysisRecord(other) if other.len() == fields.len())) { return Err(Error::InvalidShape); }
                Ok(json!({ "type": { "kind": "struct" }, "value": output }))
            }
            Value::AnalysisList(_) => {
                let len = list_length(values)?;
                let mut output = Vec::with_capacity(len);
                for index in 0..len {
                    output.push(self.authored_state(&list_item(values, index)?)?);
                }
                Ok(json!({ "type": { "kind": "array", "length": len }, "value": output }))
            }
            _ => {
                if values.iter().any(|(_, operand, _)| operand.ty != first.ty) { return Err(Error::InvalidShape); }
                let paths = values.iter().map(|(path, operand, observations)| (path.clone(), operand.value.clone(), Some(*observations)))
                    .collect::<Vec<_>>();
                let observed = self.select_observed_state(&first.ty, &paths).ok_or(Error::StateNotRefined)?;
                encode(&observed).ok_or(Error::StateNotRefined)
            }
        }
    }
}

impl PreparedExecution<'_> {
    fn named<'a>(&mut self, values: &Values<'a>, name: &str) -> Result<Values<'a>, AuthoredOutputError> {
        use AuthoredOutputError as Error;
        values.iter().map(|(path, operand, observations)| {
            let value = match &operand.value {
                Value::AnalysisRecord(fields) => fields.get(name).cloned().ok_or(Error::InvalidShape)?,
                Value::Record(record) => {
                    let SemanticLookup::Found(SemanticDefinition::Struct { fields, .. }) =
                        self.nominal_definition(&record.owner) else { return Err(Error::StateNotRefined); };
                    let field = fields.into_iter().find(|field| field.name == name).ok_or(Error::InvalidShape)?;
                    AnalysisOperand { ty: field.ty,
                        value: record.field(&record.owner, name).cloned().ok_or(Error::InvalidShape)? }
                }
                _ => return Err(Error::InvalidShape),
            };
            Ok((path.clone(), value, *observations))
        }).collect()
    }
}

fn list_item<'a>(values: &Values<'a>, index: usize) -> Result<Values<'a>, AuthoredOutputError> {
    use AuthoredOutputError as Error;
    let mut results = Vec::new();
    for (path, value, observations) in values {
        if let Value::AnalysisList(items) = &value.value {
            results.push((path.clone(), items.get(index).cloned().ok_or(Error::InvalidShape)?, *observations));
            continue;
        }
        let element = match &value.ty {
            SemanticType::Array { element, .. } | SemanticType::RuntimeArray { element } => element,
            _ => return Err(Error::InvalidShape),
        };
        let index = Term::constant(index);
        let selected = match &value.value {
            Value::Array(array) => {
                let read = array.project(path, &index);
                if !read.outside.is_empty() { return Err(Error::InvalidShape); }
                if !read.unresolved.is_empty() { return Err(Error::StateNotRefined); }
                read.values
            }
            Value::SparseArray(array) => array.cells.read(path, &index).into_iter().map(|(path, cell)| match cell {
                CellContent::Known(value) => Ok((path, value)),
                CellContent::Unwritten { .. } | CellContent::Unresolved => Err(Error::NonConcrete("files")),
            }).collect::<Result<Vec<_>, _>>()?,
            _ => return Err(Error::InvalidShape),
        };
        results.extend(selected.into_iter().map(|(path, value)| (path, AnalysisOperand {
            ty: element.as_ref().clone(), value,
        }, *observations)));
    }
    Ok(results)
}

fn list_length(values: &Values<'_>) -> Result<usize, AuthoredOutputError> {
    singleton(values, |path, operand| match &operand.value {
        Value::AnalysisList(items) => Some(items.len()),
        Value::Array(items) => Some(items.authored_length()),
        Value::SparseArray(items) => usize::try_from(items.extent.singleton(path)?).ok(),
        _ => None,
    }).ok_or(AuthoredOutputError::NonConcrete("files"))
}

fn singleton_text(values: &Values<'_>, field: &'static str) -> Result<String, AuthoredOutputError> {
    singleton(values, |_, value| match &value.value {
        Value::Text(text) => Some(text.to_string()), _ => None,
    }).ok_or(AuthoredOutputError::NonConcrete(field))
}

fn singleton<T: Eq>(values: &Values<'_>, mut select: impl FnMut(&PathCondition, &AnalysisOperand) -> Option<T>)
    -> Option<T>
{
    let (first, rest) = values.split_first()?;
    let expected = select(&first.0, &first.1)?;
    rest.iter().all(|(path, value, _)| select(path, value).as_ref() == Some(&expected)).then_some(expected)
}

fn type_json(ty: &SemanticType) -> Option<Json> {
    Some(match ty {
        SemanticType::Primitive(primitive) => json!({ "kind": match primitive {
            SemanticPrimitive::Unit => "unit", SemanticPrimitive::Bool => "bool",
            SemanticPrimitive::I8 => "i8", SemanticPrimitive::I16 => "i16", SemanticPrimitive::I32 => "i32",
            SemanticPrimitive::I64 => "i64", SemanticPrimitive::I128 => "i128",
            SemanticPrimitive::U8 => "u8", SemanticPrimitive::U16 => "u16", SemanticPrimitive::U32 => "u32",
            SemanticPrimitive::U64 => "u64", SemanticPrimitive::U128 => "u128",
            SemanticPrimitive::F32 => "f32", SemanticPrimitive::F64 => "f64",
            SemanticPrimitive::Char => "char", SemanticPrimitive::ArtifactId => "artifact_id",
            SemanticPrimitive::StorageRegion => "storage_region",
        } }),
        SemanticType::Struct { name, .. } => json!({ "kind": "struct", "name": name }),
        SemanticType::Enum { name, .. } => json!({ "kind": "enum", "name": name }),
        SemanticType::RawPointer(target) =>
            json!({ "kind": "raw_pointer", "target": type_json(target)? }),
        SemanticType::CheckedReference { mutability, inner } => {
            use super::super::ScalarReferenceMutability::{Mutable, Shared};
            json!({ "kind": "checked_reference", "target": type_json(inner)?,
                "mutability": match mutability { Shared => "shared", Mutable => "mutable" },
            })
        }
        SemanticType::Array { element, length } =>
            json!({ "kind": "array", "length": length, "element": type_json(element)? }),
        SemanticType::RuntimeArray { element } =>
            json!({ "kind": "runtime_array", "element": type_json(element)? }),
        SemanticType::TypeParameter(index) => json!({ "kind": "type_parameter", "index": index }),
        _ => return None,
    })
}

fn encode_sparse_array(
    length: Json, basis: &super::selected_state::GeneratedArrayBasis,
    overrides: &[(num_bigint::BigInt, SelectedState)],
) -> Option<Json> {
    use super::selected_state::GeneratedArrayBasis;
    let elements = match basis {
        GeneratedArrayBasis::Constant(value) => json!({ "kind": "constant", "element": encode(value)? }),
        GeneratedArrayBasis::Index => json!({ "kind": "index" }),
        GeneratedArrayBasis::IndexQuotient(divisor) => json!({ "kind": "index_quotient", "divisor": divisor.get() }),
        GeneratedArrayBasis::Unwritten => json!({ "kind": "unwritten" }),
        GeneratedArrayBasis::RawBacking => json!({ "kind": "raw_backing" }),
    };
    let overrides = overrides.iter().map(|(index, value)|
        Some(json!({"index": integer_json(index)?, "value": encode(value)?}))).collect::<Option<Vec<_>>>()?;
    let kind = if matches!(basis, GeneratedArrayBasis::Unwritten) { "sparse_array" } else { "generated_array" };
    Some(json!({ "kind": kind, "length": length, "elements": elements, "overrides": overrides }))
}

fn encode(state: &SelectedState) -> Option<Json> {
    Some(json!({ "type": type_json(&state.ty)?, "value": encode_value(&state.value)? }))
}

fn symbolic_integer_json(bounds: &IntegerInterval) -> Option<Json> {
    Some(json!({ "kind": "symbolic_integer", "minimum": integer_json(&bounds.low)?,
        "maximum": integer_json(&bounds.high)? }))
}

fn encode_value(value: &SelectedValue) -> Option<Json> {
    Some(match value {
        SelectedValue::Unit => Json::Null,
        SelectedValue::GlobalRegion => json!({ "kind": "global" }),
        SelectedValue::Boolean(ConditionFact::AlwaysTrue) => Json::Bool(true),
        SelectedValue::Boolean(ConditionFact::AlwaysFalse) => Json::Bool(false),
        SelectedValue::Boolean(ConditionFact::BothPossible) => json!({ "kind": "alternatives", "values": [false, true] }),
        SelectedValue::Char(values) => alternatives(values.iter().map(|value| Some(Json::String(value.to_string()))))?,
        SelectedValue::Text(values) | SelectedValue::ArtifactId(values) =>
            alternatives(values.iter().map(|value| Some(Json::String(value.clone()))))?,
        SelectedValue::Float32(values) => alternatives(values.iter().map(|bits|
            Number::from_f64(f64::from(f32::from_bits(*bits))).map(Json::Number)))?,
        SelectedValue::Float64(values) => alternatives(values.iter().map(|bits|
            Number::from_f64(f64::from_bits(*bits)).map(Json::Number)))?,
        SelectedValue::FiniteScalar { order, intervals } =>
            alternatives(intervals.iter().map(|interval| ranked_interval_json(*order, interval)))?,
        SelectedValue::FloatProgressions { order, intervals, strides } =>
            alternatives(intervals.iter().map(|interval| ranked_interval_json(*order, interval))
                .chain(strides.iter().map(progression_json)))?,
        SelectedValue::WidenedF32 { f64_intervals, integer_strides, f32_intervals } =>
            alternatives(f64_intervals.iter().map(|interval| ranked_interval_json(FiniteOrder::F64, interval))
                .chain(integer_strides.iter().map(progression_json))
                .chain(f32_intervals.iter().map(|interval| Some(json!({
                    "kind": "float_embedding", "source": "f32",
                    "values": ranked_interval_json(FiniteOrder::F32, interval)?,
                })))))?,
        SelectedValue::FloatRankImage { order, intervals, representation_strides, integer_strides,
            f32_intervals, symbolic_bounds } =>
            alternatives(intervals.iter().map(|interval| ranked_interval_json(*order, interval))
                .chain(integer_strides.iter().map(progression_json))
                .chain(f32_intervals.iter().map(|interval| Some(json!({
                    "kind": "float_embedding", "source": "f32",
                    "values": ranked_interval_json(FiniteOrder::F32, interval)?,
                }))))
                .chain(representation_strides.iter().map(|stride| Some(json!({
                    "kind": "float_rank_stride",
                    "minimum_rank": integer_json(&stride.low)?, "maximum_rank": integer_json(&stride.high)?,
                    "stride": integer_json(&stride.step)?,
                }))))
                .chain(symbolic_bounds.iter().map(|bounds| {
                    let interval = ranked_interval_json(*order, bounds)?;
                    Some(json!({
                        "kind": "symbolic_float", "minimum": interval.get("minimum")?,
                        "maximum": interval.get("maximum")?,
                    }))
                })))?,
        SelectedValue::Enumeration(variants) => alternatives(variants.iter().map(|variant| {
            let payload = variant.payload.iter().map(encode).collect::<Option<Vec<_>>>()?;
            Some(json!({ "variant": variant.name, "payload": payload }))
        }))?,
        SelectedValue::Integer(intervals) => match intervals.as_slice() {
            [] => return None,
            [single] => interval_json(single)?,
            several => json!({ "kind": "alternatives", "values": several.iter().map(interval_json).collect::<Option<Vec<_>>>()? }),
        },
        SelectedValue::IntegerProgressions { intervals, strides } =>
            alternatives(intervals.iter().map(interval_json).chain(strides.iter().map(progression_json)))?,
        SelectedValue::IntegerObservations { intervals, strides, symbolic_bounds } =>
            alternatives(intervals.iter().map(interval_json).chain(strides.iter().map(progression_json))
                .chain(symbolic_bounds.iter().map(symbolic_integer_json)))?,
        SelectedValue::IntegerWithSquares { intervals, strides, symbolic_bounds, squares } =>
            alternatives(intervals.iter().map(interval_json).chain(strides.iter().map(progression_json))
                .chain(symbolic_bounds.iter().map(symbolic_integer_json)).chain(squares.iter().map(|image| Some(json!({
                    "kind": "square_progression",
                    "minimum_magnitude": integer_json(&image.minimum_magnitude)?,
                    "maximum_magnitude": integer_json(&image.maximum_magnitude)?,
                    "magnitude_step": integer_json(&image.magnitude_step)?,
                    "subtract": integer_json(&image.subtract)?,
                })))))?,
        SelectedValue::Record(fields) => Json::Object(fields.iter().map(|(name, field)|
            Some((name.clone(), encode(field)?))).collect::<Option<Map<_, _>>>()?),
        SelectedValue::Array(elements) => Json::Array(elements.iter().map(encode).collect::<Option<Vec<_>>>()?),
        SelectedValue::ArrayAlternatives(arrays) => alternatives(arrays.iter().map(|array|
            Some(Json::Array(array.iter().map(encode).collect::<Option<Vec<_>>>()?))))?,
        SelectedValue::ArrayChoices(choices) => alternatives(choices.iter().map(encode_value))?,
        SelectedValue::GeneratedArray(arrays) => alternatives(arrays.iter().map(|array|
            encode_sparse_array(integer_json(&array.length)?, &array.basis, &array.overrides)))?,
        SelectedValue::VariableSparseArray(arrays) => alternatives(arrays.iter().map(|array|
            encode_sparse_array(encode(&array.length)?, &array.basis, &array.overrides)))?,
        SelectedValue::PartiallyObservedSparseArray(arrays) => alternatives(arrays.iter().map(|array| {
            // The baseline describes coordinates outside the observed
            // alternatives; a symbolic coordinate is not a concrete key.
            let Json::Object(mut object) = encode_sparse_array(encode(&array.length)?, &array.basis, &[])?
                else { return None; };
            object.insert("kind".into(), json!("partially_observed_sparse_array"));
            object.remove("overrides");
            let observations = array.cells.iter().map(|cell| Some(json!({
                "coordinate": encode(&cell.coordinate)?, "value": encode(&cell.value)?,
                "may_be_outside_view": cell.may_be_outside_view,
            }))).collect::<Option<Vec<_>>>()?;
            object.insert("observations".into(), json!(observations));
            Some(Json::Object(object))
        }))?,
        SelectedValue::SymbolicValue => json!({ "kind": "symbolic_value" }),
        SelectedValue::Pointer { null, address } => {
            let mut possibilities = Vec::new();
            if *null { possibilities.push(Some(Json::Null)); }
            if *address { possibilities.push(Some(json!({ "kind": "symbolic_address", "non_null": true }))); }
            alternatives(possibilities)?
        }
    })
}

fn alternatives(values: impl IntoIterator<Item = Option<Json>>) -> Option<Json> {
    let mut values = values.into_iter().collect::<Option<Vec<_>>>()?;
    match values.len() {
        0 => None,
        1 => values.pop(),
        _ => Some(json!({ "kind": "alternatives", "values": values })),
    }
}

fn ranked_interval_json(order: FiniteOrder, interval: &IntegerInterval) -> Option<Json> {
    let literal = |bound: &num_bigint::BigInt| match order.value_at(u64::try_from(bound).ok()?)? {
        Value::Char(ch) => Some(Json::String(ch.to_string())),
        Value::Float32(bits) => Number::from_f64(f64::from(f32::from_bits(bits))).map(Json::Number),
        Value::Float64(bits) => Number::from_f64(f64::from_bits(bits)).map(Json::Number),
        _ => None,
    };
    let minimum = literal(&interval.low)?;
    if interval.low == interval.high { return Some(minimum); }
    let maximum = literal(&interval.high)?;
    Some(json!({ "kind": "range", "minimum": minimum, "maximum": maximum }))
}

fn progression_json(value: &super::IntegerProgression) -> Option<Json> {
    let mut range = interval_json(&IntegerInterval { low: value.low.clone(), high: value.high.clone() })?;
    if let Some(object) = range.as_object_mut() {
        object.insert("stride".into(), Json::Number(Number::from_str(&value.step.to_str_radix(10)).ok()?));
    }
    Some(range)
}

fn integer_json(value: &num_bigint::BigInt) -> Option<Json> {
    Some(Json::Number(Number::from_str(&value.to_str_radix(10)).ok()?))
}

fn interval_json(interval: &IntegerInterval) -> Option<Json> {
    let minimum = Number::from_str(&interval.low.to_str_radix(10)).ok()?;
    if interval.low == interval.high { return Some(Json::Number(minimum)); }
    let maximum = Number::from_str(&interval.high.to_str_radix(10)).ok()?;
    Some(json!({ "kind": "range", "minimum": minimum, "maximum": maximum }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_u128_output_never_rounds_through_a_host_float() {
        let value = u128::MAX;
        let output = encode(&SelectedState {
            ty: SemanticType::Primitive(SemanticPrimitive::U128),
            value: SelectedValue::Integer(vec![IntegerInterval { low: value.into(), high: value.into() }]),
        }).unwrap().to_string();
        assert!(output.contains(&value.to_string()));
        assert!(output.contains("\"kind\":\"u128\""));
    }
}
