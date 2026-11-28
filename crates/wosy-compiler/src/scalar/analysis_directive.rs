use super::{typecheck::expression_span, *};
use std::collections::HashSet;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CheckerOperation {
    Require,
    Narrow,
}

impl CheckerOperation {
    fn from_member(receiver: Option<&str>, name: &str) -> Option<Self> {
        match (receiver, name) {
            (Some("core"), "require") => Some(Self::Require),
            (Some("core"), "narrow") => Some(Self::Narrow),
            _ => None,
        }
    }
}

pub(super) struct CheckerDirective<'a> {
    #[cfg_attr(not(any(test, feature = "internal-checker")), allow(dead_code))]
    pub(super) operation: CheckerOperation,
    pub(super) condition: &'a ScalarExpression,
    pub(super) output: CheckerOutput<'a>,
}

pub(super) struct CheckerOutput<'a> {
    pub(super) stdout: Option<&'a ScalarExpression>,
    pub(super) stderr: Option<&'a ScalarExpression>,
    pub(super) code: Option<&'a ScalarExpression>,
    pub(super) files: Option<Vec<CheckerFileOutput<'a>>>,
    #[cfg_attr(not(any(test, feature = "internal-checker")), allow(dead_code))]
    pub(super) files_literal: Option<ByteSpan>,
}

pub(super) struct CheckerFileOutput<'a> {
    pub(super) path: &'a ScalarExpression,
    pub(super) content: CheckerFileContent<'a>,
}

#[cfg_attr(not(test), allow(dead_code))]
pub(super) enum CheckerFileContent<'a> {
    State(&'a ScalarExpression),
    Text(&'a ScalarExpression),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct CheckerDirectiveShapeError {
    pub(super) span: ByteSpan,
    pub(super) kind: CheckerDirectiveShapeErrorKind,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CheckerDirectiveShapeErrorKind {
    CallShape,
    ExpectedRecord,
    ExpectedList,
    UnknownField,
    DuplicateField,
    MissingPath,
    ExpectedOneContent,
}

impl<'a> CheckerDirective<'a> {
    pub(super) fn from_expression(
        expression: &'a ScalarExpression,
    ) -> Option<Result<Self, CheckerDirectiveShapeError>> {
        let ScalarExpression::Call {
            receiver,
            name,
            type_arguments,
            arguments,
            span,
            ..
        } = expression
        else {
            return None;
        };
        let operation = CheckerOperation::from_member(receiver.as_deref(), name)?;
        let [condition, output] = arguments.as_slice() else {
            return Some(Err(error(*span, CheckerDirectiveShapeErrorKind::CallShape)));
        };
        if !type_arguments.is_empty() {
            return Some(Err(error(*span, CheckerDirectiveShapeErrorKind::CallShape)));
        }
        Some(CheckerOutput::from_expression(output).map(|output| Self {
            operation,
            condition,
            output,
        }))
    }
}

impl CheckerDirectiveShapeErrorKind {
    pub(super) fn message(self) -> &'static str {
        match self {
            Self::CallShape => "checker directive requires a condition and an output record",
            Self::ExpectedRecord => "checker directive requires a record literal",
            Self::ExpectedList => "checker output files require a list literal",
            Self::UnknownField => "unknown checker output field",
            Self::DuplicateField => "duplicate checker output field",
            Self::MissingPath => "checker output file requires a path",
            Self::ExpectedOneContent => "checker output file requires exactly one of state or text",
        }
    }
}

impl<'a> CheckerOutput<'a> {
    fn from_expression(expression: &'a ScalarExpression) -> Result<Self, CheckerDirectiveShapeError> {
        let [stdout, stderr, code, files] =
            record_fields(expression, ["stdout", "stderr", "code", "files"])?;
        let files_literal = files.map(expression_span);
        let files = files
            .map(|expression| {
                let ScalarExpression::ArrayLiteral { elements, .. } = expression else {
                    return Err(error(
                        expression_span(expression),
                        CheckerDirectiveShapeErrorKind::ExpectedList,
                    ));
                };
                elements.iter().map(CheckerFileOutput::from_expression).collect()
            })
            .transpose()?;
        Ok(Self { stdout, stderr, code, files, files_literal })
    }
}

impl<'a> CheckerFileOutput<'a> {
    fn from_expression(expression: &'a ScalarExpression) -> Result<Self, CheckerDirectiveShapeError> {
        let [path, state, text] = record_fields(expression, ["path", "state", "text"])?;
        let span = expression_span(expression);
        let path = path.ok_or_else(|| error(span, CheckerDirectiveShapeErrorKind::MissingPath))?;
        let content = match (state, text) {
            (Some(state), None) => CheckerFileContent::State(state),
            (None, Some(text)) => CheckerFileContent::Text(text),
            _ => return Err(error(span, CheckerDirectiveShapeErrorKind::ExpectedOneContent)),
        };
        Ok(Self { path, content })
    }
}

fn record_fields<'a, const N: usize>(
    expression: &'a ScalarExpression,
    names: [&str; N],
) -> Result<[Option<&'a ScalarExpression>; N], CheckerDirectiveShapeError> {
    use CheckerDirectiveShapeErrorKind::*;
    let ScalarExpression::StructLiteral { fields, .. } = expression else {
        return Err(error(expression_span(expression), ExpectedRecord));
    };
    let mut values = [None; N];
    for field in fields {
        let index = names
            .iter()
            .position(|name| *name == field.name.as_str())
            .ok_or_else(|| error(field.name_span, UnknownField))?;
        if values[index].replace(&field.value).is_some() {
            return Err(error(field.name_span, DuplicateField));
        }
    }
    Ok(values)
}

fn error(span: ByteSpan, kind: CheckerDirectiveShapeErrorKind) -> CheckerDirectiveShapeError {
    CheckerDirectiveShapeError { span, kind }
}


pub(super) fn is_directive_statement(item: &CstNode) -> bool {
    let mut children = item.children();
    let Some(mut node) = children.next() else { return false; };
    if item.kind() != SyntaxKind::BlockItem || children.next().is_some() {
        return false;
    }
    while matches!(node.kind(), SyntaxKind::Expression | SyntaxKind::Primary) {
        let mut children = node.children();
        let Some(inner) = children.next() else { return false; };
        if children.next().is_some() { return false; }
        node = inner;
    }
    if node.kind() != SyntaxKind::Call { return false; }
    let Some(qualified) = node.children().find(|child| child.kind() == SyntaxKind::QualifiedCall) else { return false; };
    let mut names = qualified.children_with_tokens().filter_map(|child| child.into_token())
        .filter(|token| token.kind() == SyntaxKind::Identifier);
    matches!((names.next(), names.next(), names.next()), (Some(receiver), Some(name), None)
        if CheckerOperation::from_member(Some(receiver.text()), name.text()).is_some())
}

pub(super) fn erase_runtime(items: &mut [ScalarItem], checked: &HashSet<*const ScalarExpression>) {
    if checked.is_empty() { return; }
    fn place(p: &mut ScalarPlace, checked: &HashSet<*const ScalarExpression>) {
        match p {
            ScalarPlace::Field { base, .. } => place(base, checked),
            ScalarPlace::Index { base, index, .. } => { place(base, checked); expr(index, checked); }
            ScalarPlace::Dereference { pointer, .. } => expr(pointer, checked),
            ScalarPlace::Name { .. } | ScalarPlace::Contextual { .. } => {}
        }
    }
    fn expr(e: &mut ScalarExpression, checked: &HashSet<*const ScalarExpression>) {
        if checked.contains(&std::ptr::from_ref(e)) {
            *e = ScalarExpression::Block(ScalarBlock {
                items: Vec::new(), terminated_items: Vec::new(), final_output_values: Vec::new(),
                span: expression_span(e), unsafe_context: false,
            });
            return;
        }
        use ScalarExpression::*;
        match e {
            RawAddress { place: p, .. } | CheckedAddress { place: p, .. } |
            Dereference { place: p, .. } | IndexedRead { place: p, .. } => place(p, checked),
            StructLiteral { fields, .. } => for field in fields { expr(&mut field.value, checked); },
            ArrayLiteral { elements, .. } | Call { arguments: elements, .. } =>
                for element in elements { expr(element, checked); },
            Binary { left, right, .. } => { expr(left, checked); expr(right, checked); }
            Unary { operand, .. } | ValueField { receiver: operand, .. } => expr(operand, checked),
            If { condition, then_branch, else_branch, .. } => {
                expr(condition, checked); block(then_branch, checked); block(else_branch, checked);
            }
            UnitIf { condition, then_branch, .. } => { expr(condition, checked); block(then_branch, checked); }
            Block(b) => block(b, checked),
            // RuntimeMatch holds a sealed prepared occurrence, not executable expression nodes.
            RuntimeMatch(_) | Name { .. } | Contextual { .. } | Member { .. } | Integer { .. } |
            InvalidInteger { .. } | Float { .. } | InvalidFloat { .. } | Boolean { .. } |
            Char { .. } | Utf8 { .. } => {}
        }
    }
    fn binding(binding: &mut ScalarBinding, checked: &HashSet<*const ScalarExpression>) {
        expr(&mut binding.value, checked);
        for output in &mut binding.output_values { expr(&mut output.value, checked); }
    }
    fn item(item: &mut ScalarBlockItem, checked: &HashSet<*const ScalarExpression>) {
        match item {
            ScalarBlockItem::LocalBinding(b) => binding(b, checked),
            ScalarBlockItem::Expression(e) => expr(e, checked),
            ScalarBlockItem::Assignment(a) => {
                for target in &mut a.targets { place(&mut target.place, checked); }
                expr(&mut a.value, checked);
                for value in &mut a.values { expr(value, checked); }
            }
        }
    }
    fn block(b: &mut ScalarBlock, checked: &HashSet<*const ScalarExpression>) {
        for member in &mut b.items { item(member, checked); }
        for output in &mut b.final_output_values { expr(&mut output.value, checked); }
    }
    fn function(f: &mut ScalarFunction, checked: &HashSet<*const ScalarExpression>) {
        block(&mut f.body, checked);
        for arm in &mut f.overload_arms { function(arm, checked); }
    }
    for root in items {
        match root {
            ScalarItem::Binding(b) => binding(b, checked),
            ScalarItem::Function(f) => function(f, checked),
            ScalarItem::Executable(e) => item(e, checked),
            ScalarItem::Namespace(_) | ScalarItem::Extern(_) => {}
        }
    }
}
