//! Contextual compile-time inputs consumed by the typed execution.
//! This layer has no workspace, manifest, network, or runtime effects.

use super::{Condition, InitializedArray, IntegerType, Term, Value};
use super::super::{SemanticConstant, SemanticPrimitive, SemanticType};

pub struct CompileParameterSite<'a> {
    pub source: &'a wosy_syntax::SourceIdentity,
    pub name: &'a str,
    pub expected: &'a SemanticType,
}

/// The selected package may supply a configured value, or certify that
/// its own binding is absent. A source/decoder error is neither.
pub enum CompileParameterSelection {
    Configured(CompileParameterValue),
    Absent,
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum CompileParameterValue {
    Scalar(SemanticConstant),
    Array(Vec<Self>),
}

impl CompileParameterValue {
    /// Interpret a text override in the requested language type using the
    /// same finite number parser as authored Wosy expressions. No coercion
    /// from an invalid override into an absent configuration is allowed.
    pub fn contextual_override(expected: &SemanticType, text: &str) -> Option<Self> {
        let constant = match expected {
            SemanticType::Primitive(SemanticPrimitive::Bool) => match text {
                "true" => SemanticConstant::Boolean(true),
                "false" => SemanticConstant::Boolean(false),
                _ => return None,
            },
            SemanticType::Primitive(SemanticPrimitive::Char) => {
                let mut chars = text.chars();
                let ch = chars.next()?;
                if chars.next().is_some() { return None; }
                SemanticConstant::Char(ch)
            }
            SemanticType::Primitive(SemanticPrimitive::F32 | SemanticPrimitive::F64) =>
                SemanticConstant::FloatBits(super::super::parse_float(text)?.to_bits()),
            SemanticType::Primitive(primitive) if IntegerType::from_primitive(*primitive).is_some() => {
                let value = if let Some(negative) = text.strip_prefix('-') {
                    -super::super::parse_integer(negative)?
                } else {
                    super::super::parse_integer(text)?
                };
                SemanticConstant::Integer(value)
            }
            SemanticType::Struct { module, name } if module.package == "std" && name == "utf8" =>
                SemanticConstant::Utf8(text.as_bytes().to_vec()),
            _ => return None,
        };
        Some(Self::Scalar(constant))
    }
}

/// Structured configuration or CLI text, supplied by the authorized host.
/// Values retain the authored categories until contextual interpretation.
pub enum CompileParameterInput<'a> {
    Override(&'a str),
    Text(&'a str),
    Boolean(bool),
    Integer(i64),
    FloatLiteral(&'a str),
    Array(Vec<Self>),
}

impl CompileParameterValue {
    pub fn contextual_input(expected: &SemanticType, authored: CompileParameterInput<'_>) -> Option<Self> {
        use CompileParameterInput as Input;
        let result = match authored {
            Input::Override(text) => Self::contextual_override(expected, text)?,
            Input::Text(text) => Self::Scalar(match expected {
                SemanticType::Primitive(SemanticPrimitive::Char) => {
                    let mut chars = text.chars();
                    let ch = chars.next()?;
                    if chars.next().is_some() { return None; }
                    SemanticConstant::Char(ch)
                }
                SemanticType::Struct { module, name } if module.package == "std" && name == "utf8" =>
                    SemanticConstant::Utf8(text.as_bytes().to_vec()),
                _ => return None,
            }),
            Input::Boolean(value) => Self::Scalar(SemanticConstant::Boolean(value)),
            Input::Integer(value) => Self::Scalar(SemanticConstant::Integer(value.into())),
            Input::FloatLiteral(value) => Self::Scalar(SemanticConstant::FloatBits(super::super::parse_float(value)?.to_bits())),
            Input::Array(elements) => {
                let SemanticType::Array { element, length } = expected else { return None; };
                if usize::try_from(*length).ok()? != elements.len() { return None; }
                return Some(Self::Array(elements.into_iter().map(|authored|
                    Self::contextual_input(element, authored)).collect::<Option<Vec<_>>>()?));
            }
        };
        result.fits_scalar_type(expected).then_some(result)
    }

    fn fits_scalar_type(&self, expected: &SemanticType) -> bool {
        match (self, expected) {
            (Self::Scalar(SemanticConstant::Boolean(_)), SemanticType::Primitive(SemanticPrimitive::Bool)) |
            (Self::Scalar(SemanticConstant::Char(_)), SemanticType::Primitive(SemanticPrimitive::Char)) => true,
            (Self::Scalar(SemanticConstant::FloatBits(bits)), SemanticType::Primitive(SemanticPrimitive::F32)) =>
                (f64::from_bits(*bits) as f32).is_finite(),
            (Self::Scalar(SemanticConstant::FloatBits(bits)), SemanticType::Primitive(SemanticPrimitive::F64)) =>
                f64::from_bits(*bits).is_finite(),
            (Self::Scalar(SemanticConstant::Integer(value)), SemanticType::Primitive(primitive)) =>
                IntegerType::from_primitive(*primitive).is_some_and(|ty| ty.low() <= value && value <= ty.high()),
            (Self::Scalar(SemanticConstant::Utf8(text)), SemanticType::Struct { module, name }) =>
                module.package == "std" && name == "utf8" && std::str::from_utf8(text).is_ok(),
            _ => false,
        }
    }
}

pub(super) fn compile_parameter_value(ty: &SemanticType, configured: CompileParameterValue) -> Option<Value> {
    let constant = match configured {
        CompileParameterValue::Scalar(constant) => constant,
        CompileParameterValue::Array(values) => {
            let SemanticType::Array { element, length } = ty else { return None; };
            if usize::try_from(*length).ok()? != values.len() { return None; }
            let values = values.into_iter().map(|value| compile_parameter_value(element, value)).collect::<Option<Vec<_>>>()?;
            return Some(Value::Array(InitializedArray::from_values(values)));
        }
    };
    match (ty, constant) {
        (SemanticType::Primitive(SemanticPrimitive::Bool), SemanticConstant::Boolean(value)) =>
            Some(Value::Bool(Condition::Constant(value))),
        (SemanticType::Primitive(SemanticPrimitive::Char), SemanticConstant::Char(value)) =>
            Some(Value::Char(value)),
        (SemanticType::Primitive(SemanticPrimitive::F32), SemanticConstant::FloatBits(bits)) => {
            let value = f64::from_bits(bits) as f32;
            value.is_finite().then(|| Value::Float32(value.to_bits()))
        }
        (SemanticType::Primitive(SemanticPrimitive::F64), SemanticConstant::FloatBits(bits)) =>
            f64::from_bits(bits).is_finite().then_some(Value::Float64(bits)),
        (SemanticType::Primitive(primitive), SemanticConstant::Integer(value)) => {
            let integer = IntegerType::from_primitive(*primitive)?;
            (integer.low() <= &value && &value <= integer.high()).then(|| Value::Integer(Term::constant(value)))
        }
        (SemanticType::Struct { module, name }, SemanticConstant::Utf8(text)) if module.package == "std" && name == "utf8" =>
            Some(Value::Text(std::str::from_utf8(&text).ok()?.into())),
        _ => None,
    }
}
