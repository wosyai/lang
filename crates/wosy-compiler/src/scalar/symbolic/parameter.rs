//! Contextual compile-time inputs consumed by the typed execution.
//! This layer has no workspace, manifest, network, or runtime effects.

use super::{Condition, InitializedArray, IntegerType, ObservedOperation, Term, Value};
use super::super::{CoreOperationId, SemanticExecutionAddress as Root, SemanticInvocationTarget, SemanticLookup,
    SemanticNode as Node, SemanticOperandRole as Role, SemanticOperation as Op, UnaryOperator};
use super::super::{SemanticConstant, SemanticPrimitive, SemanticType};

pub struct CompileParameterSite<'a> {
    pub source: &'a wosy_syntax::SourceIdentity,
    pub name: &'a str,
    pub expected: &'a SemanticType,
}

/// Source-local typed parameter read from the same executable Prepare used
/// by both projections. The call and default are retained independently
/// from any selected host value or downstream Check result.
pub struct PreparedCompileParameter {
    pub location: wosy_syntax::SourceSpan,
    pub name: String,
    pub expected: SemanticType,
    root: Root,
    default: Option<usize>,
    snapshot: std::sync::Arc<()>,
}

/// One literal selected by executing the actual default expression on
/// a closed lexical snapshot. Occurrences are live Prepare addresses;
/// translation to a durable source anchor belongs to the consumer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RuntimeResolvedParameterDefault {
    pub root: Root,
    pub occurrence: usize,
    pub type_arguments: Vec<SemanticType>,
    pub location: wosy_syntax::SourceSpan,
    pub outcome: CompileParameterValue,
    pub name: String,
    pub expected: SemanticType,
}

#[derive(Debug, Eq, PartialEq)]
pub enum SelectedCompileParameter {
    Constant(CompileParameterValue),
    EvaluateDefault { occurrence: usize },
    Missing,
    Invalid,
    MismatchedSnapshot,
}

impl PreparedCompileParameter {
    pub fn site(&self) -> CompileParameterSite<'_> {
        CompileParameterSite { source: &self.location.source, name: &self.name, expected: &self.expected }
    }

    pub fn resolve(
        &self, execution: &mut super::PreparedExecution<'_>, selection: CompileParameterSelection,
    ) -> SelectedCompileParameter {
        if !std::sync::Arc::ptr_eq(&self.snapshot, execution.prepared.live_snapshot_token()) {
            return SelectedCompileParameter::MismatchedSnapshot;
        }
        let value = match selection {
            CompileParameterSelection::Configured(value) => value,
            CompileParameterSelection::Invalid => return SelectedCompileParameter::Invalid,
            CompileParameterSelection::Absent => match self.default {
                Some(occurrence) => match execution.static_parameter_literal(&self.root, occurrence) {
                    Some(value) => value,
                    None => return SelectedCompileParameter::EvaluateDefault { occurrence },
                },
                None => return SelectedCompileParameter::Missing,
            },
        };
        if !value.fits_type(&self.expected) { return SelectedCompileParameter::Invalid; }
        SelectedCompileParameter::Constant(value)
    }

    /// A static configuration error may be reported independently of any
    /// program counterexample. Never expose the rejected value's text.
    pub fn diagnostic(&self, selected: &SelectedCompileParameter) -> Option<crate::Diagnostic> {
        let message = match selected {
            SelectedCompileParameter::Missing =>
                format!("missing compile-time parameter `{}`", self.name),
            SelectedCompileParameter::Invalid =>
                format!("compile-time parameter `{}` does not match its contextual type", self.name),
            _ => return None,
        };
        Some(crate::Diagnostic {
            code: "B0003".into(),
            severity: crate::DiagnosticSeverity::Error,
            message,
            labels: vec![crate::DiagnosticLabel { kind: crate::DiagnosticLabelKind::Primary,
                span: self.location.clone(), message: "parameter selected here".into() }],
            notes: vec![],
        })
    }
}

impl super::PreparedExecution<'_> {
    pub fn prepared_compile_parameter(
        &mut self, root: &Root, occurrence: usize, type_arguments: &[SemanticType],
    ) -> Option<PreparedCompileParameter> {
        let SemanticLookup::Found(invocation) = self.invocation(root, occurrence) else { return None; };
        if invocation.target != SemanticInvocationTarget::Core(CoreOperationId::CompParam) { return None; }
        let [expected] = invocation.signature.outputs.as_slice() else { return None; };
        let expected = expected.substitute_arguments(type_arguments)?;
        let SemanticLookup::Found(location) = self.location(root, occurrence) else { return None; };
        let SemanticLookup::Found(operands) = self.operands(root, Node::Expression(occurrence)) else { return None; };
        let argument = |slot| operands.iter().find_map(|operand| match (operand.role, operand.child) {
            (Role::CallArgument(position), Node::Expression(ordinal)) if position == slot => Some(ordinal),
            _ => None,
        });
        let SemanticLookup::Found(ObservedOperation { constant: Some(SemanticConstant::Utf8(name)), .. }) =
            self.operation(root, argument(0)?) else { return None; };
        Some(PreparedCompileParameter { location, name: String::from_utf8(name).ok()?, expected,
            root: root.clone(), default: argument(1), snapshot: self.prepared.live_snapshot_token().clone(),
        })
    }

    fn static_parameter_literal(&mut self, root: &Root, occurrence: usize) -> Option<CompileParameterValue> {
        let SemanticLookup::Found(operation) = self.operation(root, occurrence) else { return None; };
        if let Some(scalar) = operation.constant { return Some(CompileParameterValue::Scalar(scalar)); }
        if operation.operation == Op::Unary(UnaryOperator::Negate) {
            // The grammar represents a signed literal as unary minus
            // plus its magnitude. Do not evaluate an arbitrary operand.
            let SemanticLookup::Found(operands) = self.operands(root, Node::Expression(occurrence)) else { return None; };
            let operand = operands.into_iter().find(|operand| operand.role == Role::UnaryOperand)?;
            let Node::Expression(operand) = operand.child else { return None; };
            let SemanticLookup::Found(ObservedOperation { constant: Some(constant), .. }) =
                self.operation(root, operand) else { return None; };
            return Some(CompileParameterValue::Scalar(match constant {
                SemanticConstant::Integer(value) => SemanticConstant::Integer(-value),
                SemanticConstant::FloatBits(bits) => SemanticConstant::FloatBits(bits ^ (1_u64 << 63)),
                _ => return None,
            }));
        }
        if operation.operation != Op::ConstructArray { return None; }
        let SemanticLookup::Found(operands) = self.operands(root, Node::Expression(occurrence)) else { return None; };
        let mut indexed = operands.into_iter().map(|operand| match (operand.role, operand.child) {
            (Role::AggregateElement(position), Node::Expression(child)) => Some((position, child)),
            _ => None,
        }).collect::<Option<Vec<_>>>()?;
        indexed.sort_unstable_by_key(|(position, _)| *position);
        let mut values = Vec::with_capacity(indexed.len());
        for (position, child) in indexed {
            if position != values.len() { return None; }
            values.push(self.static_parameter_literal(root, child)?);
        }
        Some(CompileParameterValue::Array(values))
    }
}

/// The selected package may supply a configured value, or certify that
/// its own binding is absent. A source/decoder error is neither.
pub enum CompileParameterSelection {
    Configured(CompileParameterValue),
    Absent,
    /// Host verified that a value exists but is ill-typed. An unavailable
    /// source still returns None rather than making either assertion.
    Invalid,
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum CompileParameterValue {
    Scalar(SemanticConstant),
    Array(Vec<Self>),
}

impl CompileParameterValue {
    pub(super) fn from_compile_observation(value: super::ConcreteCompileValue) -> Option<Self> {
        use super::ConcreteCompileLiteral;
        Some(match value.value {
            ConcreteCompileLiteral::Scalar(value) => Self::Scalar(value),
            ConcreteCompileLiteral::Array(values) => Self::Array(values.into_iter()
                .map(Self::from_compile_observation).collect::<Option<Vec<_>>>()?),
            _ => return None,
        })
    }

    /// Interpret a text override in the requested language type using the
    /// same finite number parser as authored Wosy expressions. No coercion
    /// from an invalid override into an absent configuration is allowed.
    pub fn contextual_override(expected: &SemanticType, text: &str) -> Option<Self> {
        if matches!(expected, SemanticType::Array { .. }) {
            return canonical_array_override(expected, text);
        }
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

/// Parse array overrides through the ordinary base-language CST. A
/// selected command-line spelling is data only: no assignment, application,
/// allocation, name or executable code is accepted as a parameter element.
fn canonical_array_override(expected: &SemanticType, text: &str) -> Option<CompileParameterValue> {
    use super::super::{derive_scalar_declarations_from_cst, ScalarExpression, ScalarItem, UnaryOperator};
    let text = text.trim();
    let prefix = "%%start\nu8 parameter_value = ";
    let source = wosy_syntax::SourceIdentity::new("configuration".into(), "configuration".into(),
        "compiled_parameter.w".into(), "input".into());
    let parsed = crate::parse_source(source, format!("{prefix}{text};\n%%end"), &[]);
    if !parsed.diagnostics.is_empty() { return None; }
    let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
    if !declarations.diagnostics.is_empty() { return None; }
    let [ScalarItem::Binding(binding)] = declarations.items.as_slice() else { return None; };
    let span = super::super::expression_span(&binding.value);
    if usize::try_from(span.start).ok()? != prefix.len()
        || usize::try_from(span.end).ok()? != prefix.len().checked_add(text.len())? { return None; }

    fn constant(ty: &SemanticType, expr: &ScalarExpression) -> Option<CompileParameterValue> {
        match (ty, expr) {
            (SemanticType::Array { element, length }, ScalarExpression::ArrayLiteral { elements, .. })
                if usize::try_from(*length).ok()? == elements.len() =>
                Some(CompileParameterValue::Array(elements.iter().map(|value|
                    constant(element, value)).collect::<Option<Vec<_>>>()?)),
            (_, ScalarExpression::Unary { operator: UnaryOperator::Negate, operand, .. }) => {
                let value = match SemanticConstant::from_expression(operand)? {
                    SemanticConstant::Integer(value) => SemanticConstant::Integer(-value),
                    SemanticConstant::FloatBits(bits) => SemanticConstant::FloatBits(bits ^ (1_u64 << 63)),
                    _ => return None,
                };
                let value = CompileParameterValue::Scalar(value);
                value.fits_scalar_type(ty).then_some(value)
            }
            (_, expression) => {
                let value = CompileParameterValue::Scalar(SemanticConstant::from_expression(expression)?);
                value.fits_scalar_type(ty).then_some(value)
            }
        }
    }

    let value = constant(expected, &binding.value)?;
    matches!(value, CompileParameterValue::Array(_)).then_some(value)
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

    fn fits_type(&self, expected: &SemanticType) -> bool {
        match (self, expected) {
            (Self::Array(items), SemanticType::Array { element, length }) =>
                usize::try_from(*length).ok() == Some(items.len()) && items.iter().all(|item| item.fits_type(element)),
            _ => self.fits_scalar_type(expected),
        }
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
