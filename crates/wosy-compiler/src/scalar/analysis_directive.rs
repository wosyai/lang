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


// Runtime enum match uses a lexical whitelist before scalar preparation.
// A direct directive or an authored literal-condition empty Unit form needs
// no primitive local input. The later typed gate authenticates either.
pub(super) fn is_no_input_prefix_statement(item: &CstNode) -> bool {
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
    let empty_block = |node: &CstNode| node.kind() == SyntaxKind::Block && node.children().next().is_none();
    if node.kind() == SyntaxKind::UnitIfExpr {
        let mut pieces = node.children();
        let (Some(condition), Some(body), None) = (pieces.next(), pieces.next(), pieces.next()) else { return false; };
        if !empty_block(&body) { return false; }
        // Reuse the canonical expression derivation: never classify an
        // arbitrary text spelling or accept an effectful Boolean expression.
        return matches!(derive_expression(&condition), ScalarExpression::Boolean { .. });
    }
    if empty_block(&node) { return true; }
    if node.kind() != SyntaxKind::Call { return false; }
    let Some(qualified) = node.children().find(|child| child.kind() == SyntaxKind::QualifiedCall) else { return false; };
    let mut names = qualified.children_with_tokens().filter_map(|child| child.into_token())
        .filter(|token| token.kind() == SyntaxKind::Identifier);
    matches!((names.next(), names.next(), names.next()), (Some(receiver), Some(name), None)
        if CheckerOperation::from_member(Some(receiver.text()), name.text()).is_some())
}

/// All authoritative executable children of the prepared scalar AST.
/// The parallel value/output rows are deliberately both traversed.
mod runtime_tree {
    use super::*;

    pub(super) trait Walk {
        fn enter_expr(&mut self, _: &mut ScalarExpression) -> bool { true }
        fn enter_place(&mut self, _: &mut ScalarPlace) -> bool { true }
        fn enter_binding(&mut self, _: &mut ScalarBinding) -> bool { true }
        fn enter_assignment(&mut self, _: &mut ScalarAssignment) -> bool { true }
        fn enter_item(&mut self, _: &mut ScalarBlockItem) {}
        fn enter_root(&mut self, _: &mut ScalarItem) {}

        fn place(&mut self, p: &mut ScalarPlace) {
            if !self.enter_place(p) { return; }
            match p {
                ScalarPlace::Field { base, .. } => self.place(base),
                ScalarPlace::Index { base, index, .. } => { self.place(base); self.expr(index); }
                ScalarPlace::Dereference { pointer, .. } => self.expr(pointer),
                ScalarPlace::Name { .. } | ScalarPlace::Contextual { .. } => {}
            }
        }

        fn expr(&mut self, e: &mut ScalarExpression) {
            if !self.enter_expr(e) { return; }
            use ScalarExpression::*;
            match e {
                RawAddress { place, .. } | CheckedAddress { place, .. } |
                Dereference { place, .. } | IndexedRead { place, .. } => self.place(place),
                StructLiteral { fields, .. } => for field in fields { self.expr(&mut field.value); },
                ArrayLiteral { elements, .. } | Call { arguments: elements, .. } =>
                    for element in elements { self.expr(element); },
                Binary { left, right, .. } => { self.expr(left); self.expr(right); }
                Unary { operand, .. } | ValueField { receiver: operand, .. } => self.expr(operand),
                If { condition, then_branch, else_branch, .. } => {
                    self.expr(condition); self.block(then_branch); self.block(else_branch);
                }
                UnitIf { condition, then_branch, .. } => { self.expr(condition); self.block(then_branch); }
                Block(block) => self.block(block),
                // RuntimeMatch transports a sealed prepared occurrence, not
                // expression AST. A type argument only carries type + span.
                RuntimeMatch(_) | Name { .. } | Contextual { .. } | Member { .. } | Integer { .. } |
                InvalidInteger { .. } | Float { .. } | InvalidFloat { .. } | Boolean { .. } |
                Char { .. } | Utf8 { .. } => {}
            }
        }

        fn binding(&mut self, binding: &mut ScalarBinding) {
            if !self.enter_binding(binding) { return; }
            for receiver in &mut binding.receivers {
                if let Some(length) = &mut receiver.allocation_length { self.expr(length); }
            }
            self.expr(&mut binding.value);
            for output in &mut binding.output_values { self.expr(&mut output.value); }
        }

        fn item(&mut self, item: &mut ScalarBlockItem) {
            self.enter_item(item);
            match item {
                ScalarBlockItem::LocalBinding(binding) => self.binding(binding),
                ScalarBlockItem::Expression(expression) => self.expr(expression),
                ScalarBlockItem::Assignment(assignment) => {
                    if !self.enter_assignment(assignment) { return; }
                    for target in &mut assignment.targets { self.place(&mut target.place); }
                    self.expr(&mut assignment.value);
                    for value in &mut assignment.values { self.expr(value); }
                }
            }
        }

        fn block(&mut self, block: &mut ScalarBlock) {
            for item in &mut block.items { self.item(item); }
            for output in &mut block.final_output_values { self.expr(&mut output.value); }
        }

        fn function(&mut self, function: &mut ScalarFunction) {
            self.block(&mut function.body);
            for arm in &mut function.overload_arms { self.function(arm); }
        }

        fn root(&mut self, items: &mut [ScalarItem]) {
            for root in items {
                self.enter_root(root);
                match root {
                    ScalarItem::Binding(binding) => self.binding(binding),
                    ScalarItem::Function(function) => self.function(function),
                    ScalarItem::Executable(item) => self.item(item),
                    ScalarItem::Namespace(_) | ScalarItem::Extern(_) => {}
                }
            }
        }
    }
}

use runtime_tree::Walk;

fn empty_unit(span: ByteSpan) -> ScalarExpression {
    ScalarExpression::Block(ScalarBlock {
        items: Vec::new(), terminated_items: Vec::new(), final_output_values: Vec::new(),
        span, unsafe_context: false,
    })
}

pub(super) fn erase_runtime(items: &mut [ScalarItem], checked: &HashSet<*const ScalarExpression>) {
    if checked.is_empty() { return; }
    struct Erase<'a>(&'a HashSet<*const ScalarExpression>);
    impl Walk for Erase<'_> {
        fn enter_expr(&mut self, expression: &mut ScalarExpression) -> bool {
            if !self.0.contains(&std::ptr::from_ref(expression)) { return true; }
            *expression = empty_unit(expression_span(expression));
            false
        }
    }
    Erase(checked).root(items);
}

/// Keep authored typing/static-use separate from runtime liveness. After
/// analysis operands disappear, a private contextual slot need not exist if
/// every definition is total and there are no runtime reads or address uses.
/// An unresolved contextual formal can name an enclosing lexical slot; until
/// such an edge is authenticated no deletion is allowed in that project.
pub(super) fn erase_unused_contextual_state(modules: &mut [ScalarModule]) {
    fn total_context_value(expression: &ScalarExpression, slot: Option<&ReferenceBindingId>) -> bool {
        let mut pending = vec![expression];
        while let Some(expression) = pending.pop() {
            match expression {
                ScalarExpression::Integer { .. } | ScalarExpression::Boolean { .. } => {}
                ScalarExpression::Contextual { binding, .. } if slot == Some(binding) => {}
                ScalarExpression::Binary {
                    operator: BinaryOperator::WrappingAdd | BinaryOperator::BitAnd |
                        BinaryOperator::BitOr | BinaryOperator::BitXor,
                    left, right, ..
                } => pending.extend([left.as_ref(), right.as_ref()]),
                ScalarExpression::Unary {
                    operator: UnaryOperator::BitwiseNot | UnaryOperator::LogicalNot,
                    operand, ..
                } => pending.push(operand),
                // Ordinary calls, checked arithmetic, allocation, addresses,
                // unsafe bodies and runtime control are not total proof-only work.
                _ => return false,
            }
        }
        true
    }
    fn supported_atom(ty: &ScalarType) -> bool {
        *ty == ScalarType::Bool || typecheck::is_integer_type(ty)
    }
    fn drop_binding(binding: &ScalarBinding) -> Option<&ReferenceBindingId> {
        let [receiver] = binding.receivers.as_slice() else { return None; };
        let id = receiver.contextual_storage.as_ref()?;
        (id.kind == ReferenceBindingKind::Declared && !binding.is_allocation
            && receiver.allocation_length.is_none()
            && supported_atom(&receiver.ty)
            && binding.output_values.len() == 1
            && total_context_value(&binding.value, None)
            && total_context_value(&binding.output_values[0].value, None)).then_some(id)
    }
    fn drop_assignment(assignment: &ScalarAssignment) -> Option<&ReferenceBindingId> {
        let [target] = assignment.targets.as_slice() else { return None; };
        let [value] = assignment.values.as_slice() else { return None; };
        let ScalarPlace::Contextual { binding, ty, .. } = &target.place else { return None; };
        (binding.kind == ReferenceBindingKind::Declared && supported_atom(ty)
            && total_context_value(&assignment.value, Some(binding))
            && total_context_value(value, Some(binding))).then_some(binding)
    }

    #[derive(Default)]
    struct Census {
        candidates: HashSet<ReferenceBindingId>,
        observed: HashSet<ReferenceBindingId>,
        inherited: bool,
    }
    impl Census {
        fn observe(&mut self, binding: &ReferenceBindingId) {
            self.inherited |= binding.kind == ReferenceBindingKind::ContextualFormal;
            self.observed.insert(binding.clone());
        }
    }
    impl Walk for Census {
        fn enter_expr(&mut self, expression: &mut ScalarExpression) -> bool {
            if let ScalarExpression::Contextual { binding, .. } = expression { self.observe(binding); }
            true
        }
        fn enter_place(&mut self, place: &mut ScalarPlace) -> bool {
            if let ScalarPlace::Contextual { binding, .. } = place { self.observe(binding); }
            true
        }
        fn enter_binding(&mut self, binding: &mut ScalarBinding) -> bool {
            if let Some(id) = drop_binding(binding) {
                self.candidates.insert(id.clone());
                return false;
            }
            // A non-total contextual install keeps the slot even if no
            // subsequent visible use requires its value.
            for receiver in &binding.receivers {
                if let Some(id) = &receiver.contextual_storage { self.observe(id); }
            }
            true
        }
        fn enter_assignment(&mut self, assignment: &mut ScalarAssignment) -> bool {
            // This destination is not an observable read, and the admitted
            // RHS can only mention that same private slot.
            drop_assignment(assignment).is_none()
        }
    }

    let mut census = Census::default();
    for module in &mut *modules { census.root(&mut module.items); }
    if census.inherited || census.candidates.is_empty() { return; }
    census.candidates.retain(|id| !census.observed.contains(id));
    if census.candidates.is_empty() { return; }

    struct Remove(HashSet<ReferenceBindingId>);
    impl Walk for Remove {
        fn enter_root(&mut self, item: &mut ScalarItem) {
            if let ScalarItem::Binding(binding) = item {
                if drop_binding(binding).is_some_and(|id| self.0.contains(id)) {
                    *item = ScalarItem::Executable(ScalarBlockItem::Expression(empty_unit(binding.span)));
                }
            }
        }
        fn enter_item(&mut self, item: &mut ScalarBlockItem) {
            let span = match item {
                ScalarBlockItem::LocalBinding(binding)
                    if drop_binding(binding).is_some_and(|id| self.0.contains(id)) => binding.span,
                ScalarBlockItem::Assignment(assignment)
                    if drop_assignment(assignment).is_some_and(|id| self.0.contains(id)) => assignment.span,
                _ => return,
            };
            *item = ScalarBlockItem::Expression(empty_unit(span));
        }
    }
    let mut removal = Remove(census.candidates);
    for module in modules { removal.root(&mut module.items); }
}
