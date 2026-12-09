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
                IndexedInvoke { selected, arguments, .. } => {
                    self.expr(selected);
                    for argument in arguments { self.expr(argument); }
                }
                AnonymousCallable { body, .. } => self.block(body),
                CallableLiteral(literal) => self.block(&mut literal.body),
                Match { scrutinee, arms, .. } => {
                    self.expr(scrutinee);
                    for arm in arms { self.block(&mut arm.body); }
                }
                EnumConstructor { arguments, .. } => for argument in arguments { self.expr(argument); },
                GeneratedArray { factory, count, .. } => { self.expr(factory); self.expr(count); }
                IndexedCall { place, arguments, .. } => {
                    self.place(place);
                    for argument in arguments { self.expr(argument); }
                }
                Assignment(assignment) => self.assignment(assignment),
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
                if let Some(allocator) = &mut receiver.allocator { self.expr(allocator); }
            }
            self.expr(&mut binding.value);
            for output in binding.secondary_initializers_mut() { self.expr(output); }
        }

        fn assignment(&mut self, assignment: &mut ScalarAssignment) {
            if !self.enter_assignment(assignment) { return; }
            for target in &mut assignment.targets { self.place(&mut target.place); }
            for value in &mut assignment.values { self.expr(value); }
        }

        fn item(&mut self, item: &mut ScalarBlockItem) {
            self.enter_item(item);
            match item {
                ScalarBlockItem::LocalBinding(binding) => self.binding(binding),
                ScalarBlockItem::Expression(expression) => self.expr(expression),
                ScalarBlockItem::Assignment(assignment) => self.assignment(assignment),
                ScalarBlockItem::LocalFunction(function) => self.function(function),
            }
        }

        fn block(&mut self, block: &mut ScalarBlock) {
            for item in &mut block.items { self.item(item); }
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

pub(super) fn erase_runtime(items: &mut [ScalarItem], types: &mut inference::PreparationOccurrenceTyping) {
    let checked = std::mem::take(&mut types.runtime_erased_directives);
    if checked.is_empty() { return; }
    struct Erase<'a> {
        checked: HashSet<*const ScalarExpression>,
        types: &'a mut inference::PreparationOccurrenceTyping,
    }
    impl Walk for Erase<'_> {
        fn enter_expr(&mut self, expression: &mut ScalarExpression) -> bool {
            if !self.checked.contains(&std::ptr::from_ref(expression)) { return true; }
            *expression = empty_unit(expression_span(expression));
            self.types.record_erased_unit(expression);
            false
        }
    }
    Erase { checked, types }.root(items);
}

/// Runtime liveness never changes authored static-use checks. Only total
/// values for private proven-unobserved lexical slots can disappear.
pub(super) fn erase_unused_contextual_state(
    modules: &mut [ScalarModule],
    occurrence_types: &mut [inference::PreparationOccurrenceTyping],
    owners: &[inference::ScalarAssignmentOwners],
    formal_names: &HashMap<ReferenceBindingId, Option<String>>,
) {
    fn slot_atom(ty: &ScalarType) -> bool {
        *ty == ScalarType::Bool || typecheck::is_integer_type(ty)
    }
    fn primitive_value(ty: &ScalarType) -> bool {
        slot_atom(ty) || matches!(ty, ScalarType::Char | ScalarType::F32 | ScalarType::F64)
    }
    fn total_value(
        expression: &ScalarExpression,
        slot: Option<&ReferenceBindingId>,
        types: &inference::PreparationOccurrenceTyping,
    ) -> bool {
        if !types.checked_expression_type(expression).is_some_and(primitive_value) { return false; }
        match expression {
            ScalarExpression::Integer { .. } | ScalarExpression::Boolean { .. } |
            ScalarExpression::Char { .. } | ScalarExpression::Float { .. } => true,
            ScalarExpression::Contextual { binding, .. } => slot == Some(binding),
            ScalarExpression::Binary {
                operator: BinaryOperator::IntegerMode(crate::scalar::IntegerArithmeticKind::Add, crate::scalar::IntegerArithmeticMode::Wrapping) | BinaryOperator::BitAnd |
                    BinaryOperator::BitOr | BinaryOperator::BitXor |
                    BinaryOperator::And | BinaryOperator::Or |
                    BinaryOperator::Equal | BinaryOperator::NotEqual |
                    BinaryOperator::Less | BinaryOperator::LessEqual |
                    BinaryOperator::Greater | BinaryOperator::GreaterEqual,
                left, right, ..
            } => total_value(left, slot, types) && total_value(right, slot, types),
            ScalarExpression::Unary {
                operator: UnaryOperator::BitwiseNot | UnaryOperator::LogicalNot,
                operand, ..
            } => total_value(operand, slot, types),
            // Remaining checked arithmetic can trap. Calls, ownership
            // effects, allocation, addresses and control remain in runtime.
            _ => false,
        }
    }

    struct Observers<'a> {
        names: &'a HashMap<ReferenceBindingId, Option<String>>,
        direct: HashSet<ReferenceBindingId>,
        inherited_names: HashSet<&'a str>,
        unresolved_types: Vec<ScalarType>,
    }
    impl<'a> Observers<'a> {
        fn observe(&mut self, binding: &ReferenceBindingId, ty: &ScalarType) {
            if binding.kind != ReferenceBindingKind::ContextualFormal {
                self.direct.insert(binding.clone());
            } else if let Some(Some(name)) = self.names.get(binding) {
                self.inherited_names.insert(name);
            } else if !self.unresolved_types.contains(ty) {
                // Preserve only slots with a genuinely ambiguous compatible
                // formal, never all unrelated types or known other names.
                self.unresolved_types.push(ty.clone());
            }
        }
        fn observes(&self, id: &ReferenceBindingId, name: &str, ty: &ScalarType) -> bool {
            self.direct.contains(id) || self.inherited_names.contains(name)
                || self.unresolved_types.iter().any(|other| other == ty || *other == ScalarType::Error)
        }
    }

    // The addresses are consulted only as same-tree identity; no pointer
    // gets dereferenced. Classification occurs once before mutation.
    #[derive(Default)]
    struct DropSites {
        bindings: HashMap<*const ScalarBinding, (ReferenceBindingId, String, ScalarType)>,
        assignments: HashMap<*const ScalarAssignment, ReferenceBindingId>,
    }
    struct Census<'a, 'b> {
        observers: &'a mut Observers<'b>,
        sites: &'a mut DropSites,
        types: &'a inference::PreparationOccurrenceTyping,
    }
    impl Walk for Census<'_, '_> {
        fn enter_root(&mut self, item: &mut ScalarItem) {
            if let ScalarItem::Binding(binding) = item {
                // The module member and artifact ABI can expose these
                // declarations through other preparation stages.
                for receiver in &binding.receivers {
                    if let Some(id) = &receiver.contextual_storage {
                        self.observers.observe(id, &receiver.ty);
                    }
                }
            }
        }
        fn enter_expr(&mut self, expression: &mut ScalarExpression) -> bool {
            if let ScalarExpression::Contextual { binding, ty, .. } = expression { self.observers.observe(binding, ty); }
            true
        }
        fn enter_place(&mut self, place: &mut ScalarPlace) -> bool {
            if let ScalarPlace::Contextual { binding, ty, .. } = place { self.observers.observe(binding, ty); }
            true
        }
        fn enter_binding(&mut self, binding: &mut ScalarBinding) -> bool {
            if let ([receiver], [output]) = (binding.receivers.as_slice(), binding.output_values.as_slice()) {
                if let Some(id) = &receiver.contextual_storage {
                    // output_source(0) evaluates binding.value; consistency
                    // prevents an inspection mirror from hiding a new use.
                    if id.kind == ReferenceBindingKind::Declared && !binding.is_allocation
                        && receiver.allocation_length.is_none() && slot_atom(&receiver.ty)
                        && output.position == 0 && total_value(&binding.value, None, self.types)
                    {
                        self.sites.bindings.insert(std::ptr::from_ref(binding),
                            (id.clone(), receiver.name.clone(), receiver.ty.clone()));
                        return false;
                    }
                }
            }
            for receiver in &binding.receivers {
                if let Some(id) = &receiver.contextual_storage { self.observers.observe(id, &receiver.ty); }
            }
            true
        }
        fn enter_assignment(&mut self, assignment: &mut ScalarAssignment) -> bool {
            if let ([target], [value]) = (assignment.targets.as_slice(), assignment.values.as_slice()) {
                if let ScalarPlace::Contextual { binding, ty, .. } = &target.place {
                    if binding.kind == ReferenceBindingKind::Declared && slot_atom(ty)
                        && total_value(value, Some(binding), self.types)
                    {
                        self.sites.assignments.insert(std::ptr::from_ref(assignment), binding.clone());
                        return false;
                    }
                }
            }
            true
        }
    }
    if modules.len() != occurrence_types.len() || modules.len() != owners.len() { return; }
    let mut sites = DropSites::default();
    let mut observers = Observers { names: formal_names, direct: HashSet::new(),
        inherited_names: HashSet::new(), unresolved_types: Vec::new() };
    for (module, types) in modules.iter_mut().zip(occurrence_types.iter()) {
        Census { observers: &mut observers, sites: &mut sites, types }.root(&mut module.items);
    }
    let dead: HashSet<_> = sites.bindings.values().filter_map(|(id, name, ty)|
        (!observers.observes(id, name, ty)).then_some(id.clone())).collect();
    if dead.is_empty() { return; }

    struct Remove<'a> {
        dead: &'a HashSet<ReferenceBindingId>,
        sites: &'a DropSites,
        types: &'a mut inference::PreparationOccurrenceTyping,
        assignment_outputs: &'a mut ScalarAssignmentTyping,
        owners: &'a inference::ScalarAssignmentOwners,
        source: &'a SourceIdentity,
    }
    impl Walk for Remove<'_> {
        fn enter_item(&mut self, item: &mut ScalarBlockItem) {
            let span = match item {
                ScalarBlockItem::LocalBinding(binding) if self.sites.bindings.get(&std::ptr::from_ref(binding))
                    .is_some_and(|(id, _, _)|self.dead.contains(id)) => binding.span,
                ScalarBlockItem::Assignment(assignment) if self.sites.assignments.get(&std::ptr::from_ref(assignment))
                    .is_some_and(|id|self.dead.contains(id)) => {
                    self.types.forget_erased_module_assignment(assignment);
                    self.assignment_outputs.forget_erased_assignment(
                        self.source, self.owners.function_span(assignment.span), assignment,
                    );
                    assignment.span
                },
                _ => return,
            };
            // Do not compact the Vec: surviving expressions still own
            // typed occurrence entries at their original addresses.
            *item = ScalarBlockItem::Expression(empty_unit(span));
            let ScalarBlockItem::Expression(expression) = item else { unreachable!() };
            self.types.record_erased_unit(expression);
        }
    }
    for ((module, types), owners) in modules.iter_mut().zip(occurrence_types).zip(owners) {
        Remove { dead: &dead, sites: &sites, types, owners,
            assignment_outputs: &mut module.resolved_assignment_outputs, source: &module.source,
        }.root(&mut module.items);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn typed_inherited_observer_keeps_matching_name_not_every_same_type_slot() {
        let app = SourceIdentity::new("p".into(), "app".into(), "src/main.w".into(), "pinned".into());
        let reader = SourceIdentity::new("p".into(), "app".into(), "src/reader.w".into(), "pinned".into());
        let read = |source: &SourceIdentity, text: &str| {
            let parse = crate::parse_source(source.clone(), text.into(), &[]);
            assert!(parse.diagnostics.is_empty(), "{:?}", parse.diagnostics);
            derive_scalar_declarations(parse.result.canonical_cst(), true, true, false, None, None,
                #[cfg(feature = "internal-checker")] false)
        };
        let helper_source = "%%start\ni32() read = fn { core.context.live };\n%%end";
        let caller_source = r#"%%start
            observer = namespace app "src/reader.w";
            unit() site = fn {
                i32 core.context.live = 1;
                i32 core.context.ghost = 0;
                core.require(core.context.ghost == 0,
                    {.stdout="";.stderr="";.code=19;.files=[];});
                if (observer.read() != 1) { core.system_panic(); };
            };
            site();
        %%end"#;
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let helper = read(&reader, helper_source);
            let caller = read(&app, caller_source);
            assert!(helper.contextual_places.has_pending_formals);
            assert_eq!(caller.contextual_places.declarations.len(),2);
            let (project, formals) = project_from_declarations_with_context_types(
                vec![
                    (helper, vec![]),
                    (caller, vec![ScalarNamespaceBinding {
                        binding: "observer".into(), target: reader.clone(), span: ByteSpan::new(0, 0),
                    }]),
                ], vec![reader.clone(), app.clone()], ScalarPreparationInputs { target_layout }, true,
            ).unwrap();
            assert_eq!(formals.names.len(), 1);
            assert_eq!(formals.names.values().next().and_then(|name|name.as_deref()), Some("live"));
            let (validation, _) = typecheck_scalar_project_with_formals(project, formals, false);
            assert!(validation.diagnostics.is_empty(), "{:?}", validation.diagnostics);
            let caller = validation.project.modules.iter().find(|m|m.source==app).unwrap();
            let function = caller.items.iter().find_map(|item|match item {
                ScalarItem::Function(f) if f.name=="site"=>Some(f),
                _=>None,
            }).unwrap();
            let names = function.body.items.iter().filter_map(|item|match item {
                ScalarBlockItem::LocalBinding(binding) if binding.contextual_storage().is_some() =>
                    Some(binding.name.as_str()),
                _=>None,
            }).collect::<Vec<_>>();
            assert_eq!(names,["live"]);
        }
    }
}
