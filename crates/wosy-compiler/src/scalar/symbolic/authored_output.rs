//! Materialize the author-selected output for a single structural failure.
//! This module never writes a file or renders internal solver/trace state.

use super::{AnalysisOperand, ConditionFact, ContractFailure, IntegerInterval, PathCondition,
    PreparedExecution, SelectedState, SelectedValue, Value};
use super::super::{SemanticPrimitive, SemanticType};
use serde_json::{json, Map, Number, Value as Json};
use std::{collections::BTreeSet, str::FromStr};

#[derive(Debug, Eq, PartialEq)]
pub struct AuthoredCheckOutput {
    pub stdout: String,
    pub stderr: String,
    pub code: i32,
    pub files: Vec<AuthoredFile>,
}

#[derive(Debug, Eq, PartialEq)]
pub struct AuthoredFile {
    pub path: String,
    pub content: AuthoredFileContent,
}

#[derive(Debug, Eq, PartialEq)]
pub enum AuthoredFileContent {
    Text(String),
    State(Json),
}

#[derive(Debug, Eq, PartialEq)]
pub enum AuthoredOutputError {
    Empty,
    MismatchedStructuralPath,
    NonConcrete(&'static str),
    InvalidShape,
    DuplicatePath(String),
    StateNotRefined,
}

type Values<'a> = Vec<(&'a PathCondition, &'a AnalysisOperand)>;

impl PreparedExecution<'_> {
    pub fn materialize_authored_output(&mut self, witnesses: &[&ContractFailure])
        -> Result<AuthoredCheckOutput, AuthoredOutputError>
    {
        use AuthoredOutputError as Error;
        let first = witnesses.first().ok_or(Error::Empty)?;
        let trace = first.trace.steps();
        if witnesses.iter().any(|w| w.root != first.root || w.occurrence != first.occurrence
            || w.kind != first.kind || w.trace.steps() != trace) {
            return Err(Error::MismatchedStructuralPath);
        }
        let values: Values<'_> = witnesses.iter().map(|w| (&w.path, &w.output)).collect();
        let stdout = singleton_text(&named(&values, "stdout")?, "stdout")?;
        let stderr = singleton_text(&named(&values, "stderr")?, "stderr")?;
        let codes = named(&values, "code")?;
        let code = singleton(&codes, |path, operand| {
            let Value::Integer(term) = &operand.value else { return None; };
            let range = path.integers().bounds(term);
            let exact = range.low?;
            if range.high? != exact { return None; }
            i32::try_from(exact).ok()
        }).ok_or(Error::NonConcrete("code"))?;
        let sources = named(&values, "files")?;
        let len = list_length(&sources)?;
        let mut paths = BTreeSet::new();
        let mut files = Vec::with_capacity(len);
        for index in 0..len {
            let candidates = list_item(&sources, index)?;
            let path = singleton_text(&named(&candidates, "path")?, "path")?;
            if !paths.insert(path.clone()) { return Err(Error::DuplicatePath(path)); }
            let content = match (named(&candidates, "text"), named(&candidates, "state")) {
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
        let (_, first) = values.first().ok_or(Error::Empty)?;
        match &first.value {
            Value::AnalysisRecord(fields) => {
                let mut output = Map::new();
                for (name, _) in fields.iter() {
                    output.insert(name.clone(), self.authored_state(&named(values, name)?)?);
                }
                if values.iter().any(|(_, operand)| !matches!(&operand.value,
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
                if values.iter().any(|(_, operand)| operand.ty != first.ty) { return Err(Error::InvalidShape); }
                let paths = values.iter().map(|(path, operand)| ((*path).clone(), operand.value.clone()))
                    .collect::<Vec<_>>();
                let observed = self.select_state(&first.ty, &paths).ok_or(Error::StateNotRefined)?;
                encode(&observed).ok_or(Error::StateNotRefined)
            }
        }
    }
}

fn named<'a>(values: &Values<'a>, name: &str) -> Result<Values<'a>, AuthoredOutputError> {
    values.iter().map(|(path, value)| {
        let Value::AnalysisRecord(fields) = &value.value else { return Err(AuthoredOutputError::InvalidShape); };
        Ok((*path, fields.get(name).ok_or(AuthoredOutputError::InvalidShape)?))
    }).collect()
}

fn list_item<'a>(values: &Values<'a>, index: usize) -> Result<Values<'a>, AuthoredOutputError> {
    values.iter().map(|(path, value)| {
        let Value::AnalysisList(items) = &value.value else { return Err(AuthoredOutputError::InvalidShape); };
        Ok((*path, items.get(index).ok_or(AuthoredOutputError::InvalidShape)?))
    }).collect()
}

fn list_length(values: &Values<'_>) -> Result<usize, AuthoredOutputError> {
    singleton(values, |_, value| match &value.value {
        Value::AnalysisList(items) => Some(items.len()), _ => None,
    }).ok_or(AuthoredOutputError::InvalidShape)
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
    let expected = select(first.0, first.1)?;
    rest.iter().all(|(path, value)| select(path, value).as_ref() == Some(&expected)).then_some(expected)
}

fn type_json(ty: &SemanticType) -> Option<Json> {
    Some(match ty {
        SemanticType::Primitive(primitive) => json!({ "kind": match primitive {
            SemanticPrimitive::Unit => "unit", SemanticPrimitive::Bool => "bool",
            SemanticPrimitive::I8 => "i8", SemanticPrimitive::I16 => "i16", SemanticPrimitive::I32 => "i32",
            SemanticPrimitive::I64 => "i64", SemanticPrimitive::I128 => "i128",
            SemanticPrimitive::U8 => "u8", SemanticPrimitive::U16 => "u16", SemanticPrimitive::U32 => "u32",
            SemanticPrimitive::U64 => "u64", SemanticPrimitive::U128 => "u128", _ => return None,
        } }),
        SemanticType::Struct { name, .. } => json!({ "kind": "struct", "name": name }),
        SemanticType::Array { element, length } =>
            json!({ "kind": "array", "length": length, "element": type_json(element)? }),
        _ => return None,
    })
}

fn encode(state: &SelectedState) -> Option<Json> {
    let value = match &state.value {
        SelectedValue::Unit => Json::Null,
        SelectedValue::Boolean(ConditionFact::AlwaysTrue) => Json::Bool(true),
        SelectedValue::Boolean(ConditionFact::AlwaysFalse) => Json::Bool(false),
        SelectedValue::Boolean(ConditionFact::BothPossible) => json!({ "kind": "alternatives", "values": [false, true] }),
        SelectedValue::Integer(intervals) => match intervals.as_slice() {
            [] => return None,
            [single] => interval_json(single)?,
            several => json!({ "kind": "alternatives", "values": several.iter().map(interval_json).collect::<Option<Vec<_>>>()? }),
        },
        SelectedValue::Record(fields) => Json::Object(fields.iter().map(|(name, field)|
            Some((name.clone(), encode(field)?))).collect::<Option<Map<_, _>>>()?),
        SelectedValue::Array(elements) => Json::Array(elements.iter().map(encode).collect::<Option<Vec<_>>>()?),
    };
    Some(json!({ "type": type_json(&state.ty)?, "value": value }))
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
