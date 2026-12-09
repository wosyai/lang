//! Module initialization owns the physical attempt independently from the
//! initializer. A failed attempt does not execute that initializer and an
//! authored null comparison narrows the state of this exact declaration.
use super::{
    module_binding, BinaryOperator, CoreOperationId, InitializationMember, InitializationStorage,
    ModuleInitializationCallTarget, ModuleInitializationRegion, ModuleRetirementEffects, ReferenceBindingId, ScalarAssignment,
    ScalarBinding, ScalarBlock, ScalarBlockItem, ScalarExpression, ScalarItem, ScalarPlace, ScalarType,
    SourceSpan,
};
use super::super::control::InitializerCallNodes;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub(super) enum Path {
    Sequence(Vec<Path>),
    Alternatives(Vec<Path>),
    Attempt { binding: ReferenceBindingId, initialize: Box<Path> },
    Assume { binding: ReferenceBindingId, succeeded: bool, imported: bool },
    Read { binding: ReferenceBindingId, site: SourceSpan },
    Retire { binding: ReferenceBindingId, site: SourceSpan },
    PossibleRetirements(Vec<ReferenceBindingId>),
    Terminate,
}

#[derive(Clone, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
struct State(BTreeMap<ReferenceBindingId, bool>);

pub(super) fn missing_materialization(root: &Path) -> Vec<SourceSpan> {
    let mut findings = Vec::new();
    step(root, BTreeSet::from([State::default()]), &mut findings);
    findings.sort_by_key(|site| (site.range.start, site.range.end));
    findings.dedup();
    findings
}

fn step(path: &Path, mut states: BTreeSet<State>, findings: &mut Vec<SourceSpan>) -> BTreeSet<State> {
    if states.is_empty() { return states; }
    match path {
        Path::Sequence(steps) => {
            for node in steps { states = step(node, states, findings); }
            states
        }
        Path::Alternatives(arms) => arms.iter().flat_map(|arm| step(arm, states.clone(), findings)).collect(),
        Path::Attempt { binding, initialize } => {
            let set_status = |mut state: State, succeeded| {
                state.0.insert(binding.clone(), succeeded);
                state
            };
            let succeeded = step(initialize, states.clone(), findings);
            let mut joined = succeeded.into_iter().map(|state| set_status(state, true)).collect::<BTreeSet<_>>();
            joined.extend(states.into_iter().map(|state| set_status(state, false)));
            joined
        }
        Path::Assume { binding, succeeded, imported } => states.into_iter().filter_map(|mut state| {
            if state.0.get(binding).is_some_and(|actual| actual != succeeded) { return None; }
            // A comparison of an undeclared/unseen place is not an allocation
            // receipt. It cannot fabricate a known successful attempt.
            if *imported || state.0.contains_key(binding) {
                state.0.insert(binding.clone(), *succeeded);
            }
            Some(state)
        }).collect(),
        Path::Read { binding, site } => {
            if states.iter().any(|state| state.0.get(binding) != Some(&true)) {
                findings.push(site.clone());
            }
            states
        }
        Path::Retire { binding, site } => {
            if states.iter().any(|state| state.0.get(binding) != Some(&true)) {
                findings.push(site.clone());
            }
            states.into_iter().map(|mut state| {
                state.0.insert(binding.clone(), false);
                state
            }).collect()
        }
        Path::PossibleRetirements(bindings) => {
            for binding in bindings {
                let retired = states.iter().filter(|state| state.0.get(binding) == Some(&true))
                    .cloned().map(|mut state| {
                        state.0.insert(binding.clone(), false);
                        state
                    }).collect::<Vec<_>>();
                states.extend(retired);
            }
            states
        }
        Path::Terminate => BTreeSet::new(),
    }
}

pub(super) fn collect(
    source: &super::SourceIdentity, items: &[ScalarItem],
) -> BTreeSet<ReferenceBindingId> {
    items.iter().filter_map(|item| {
        let ScalarItem::Binding(binding) = item else { return None; };
        binding.fallible_allocation_span?;
        let [receiver] = binding.receivers.as_slice() else { return None; };
        matches!(receiver.ty, ScalarType::RuntimeArray { .. } | ScalarType::Array { .. } | ScalarType::Struct(_)).then_some(module_binding(
            &SourceSpan::new(source.clone(), receiver.name_span)
        ))
    }).collect()
}

pub(super) fn validate(
    region: &ModuleInitializationRegion, items: &[ScalarItem],
    attempts: &BTreeSet<ReferenceBindingId>,
    module_retirements: &ModuleRetirementEffects,
) -> Result<Vec<SourceSpan>, String> {
    if attempts.is_empty() { return Ok(Vec::new()); }
    let nodes = InitializerCallNodes::bind(region, items)?;
    let visitor = StartupReads { region, nodes, attempts, module_retirements };
    let ordered = region.steps.iter().filter_map(|step| match &items[step.item] {
        ScalarItem::Binding(binding) => Some(visitor.binding(binding, true)),
        ScalarItem::Executable(item) => Some(visitor.item(item)),
        _ => None,
    }).collect();
    Ok(missing_materialization(&Path::Sequence(ordered)))
}

struct StartupReads<'a> {
    region: &'a ModuleInitializationRegion,
    nodes: InitializerCallNodes<'a>,
    attempts: &'a BTreeSet<ReferenceBindingId>,
    module_retirements: &'a ModuleRetirementEffects,
}

impl StartupReads<'_> {
    fn site(&self, span: wosy_syntax::ByteSpan) -> SourceSpan {
        SourceSpan::new(self.region.source.clone(), span)
    }
    fn item(&self, item: &ScalarBlockItem) -> Path {
        match item {
            ScalarBlockItem::LocalBinding(binding) => self.binding(binding, false),
            ScalarBlockItem::LocalFunction(_) => Path::Sequence(Vec::new()),
            ScalarBlockItem::Expression(value) => self.expression(value),
            ScalarBlockItem::Assignment(assignment) => self.assignment(assignment),
        }
    }
    fn binding(&self, binding: &ScalarBinding, module: bool) -> Path {
        let mut order = Vec::new();
        for receiver in &binding.receivers {
            if let Some(allocator) = &receiver.allocator { order.push(self.expression(allocator)); }
            if let Some(length) = &receiver.allocation_length { order.push(self.expression(length)); }
        }
        if let [receiver] = binding.receivers.as_slice() {
            let id = module_binding(&self.site(receiver.name_span));
            if module && binding.fallible_allocation_span.is_some() && self.attempts.contains(&id) {
                let initialize = if let (ScalarType::RuntimeArray { .. }, ScalarExpression::GeneratedArray { factory, count, .. }) =
                    (&receiver.ty, &binding.value) {
                    // The factory value and capacity are selected before the
                    // buffer attempt. Invocations run only on success.
                    order.push(self.expression(factory));
                    order.push(self.expression(count));
                    Path::Sequence(Vec::new())
                } else { self.expression(&binding.value) };
                order.push(Path::Attempt { binding: id, initialize: Box::new(initialize) });
                return Path::Sequence(order);
            }
        }
        if !binding.is_raw_uninitialized() {
            // AST output values can include generated projections of a
            // single result expression; their receiver count never causes
            // the source call to be evaluated again.
            if binding.output_origin == crate::scalar::ScalarBindingOutputOrigin::IndependentExpressions {
                order.extend((0..binding.output_values.len()).filter_map(|position| match binding.output_source(position) {
                    crate::scalar::ScalarBindingOutput::Evaluate(value) => Some(self.expression(value)),
                    _ => None,
                }));
            } else {
                order.push(self.expression(&binding.value));
            }
        }
        Path::Sequence(order)
    }
    fn block(&self, block: &ScalarBlock) -> Path {
        Path::Sequence(block.items.iter().map(|item| self.item(item)).collect())
    }
    fn assignment(&self, assignment: &ScalarAssignment) -> Path {
        Path::Sequence(assignment.values.iter().map(|value| self.expression(value)).chain(
            assignment.targets.iter().map(|target| self.place(&target.place))
        ).collect())
    }
    fn observe(&self, declaration: Option<SourceSpan>, site: SourceSpan) -> Path {
        let Some(binding) = declaration.as_ref().map(module_binding).filter(|id| self.attempts.contains(id)) else {
            return Path::Sequence(Vec::new());
        };
        Path::Read { binding, site }
    }
    fn place(&self, place: &ScalarPlace) -> Path {
        match place {
            ScalarPlace::Contextual { .. } => Path::Sequence(Vec::new()),
            ScalarPlace::Name { span, .. } => self.observe(self.nodes.module_place_value(place), self.site(*span)),
            ScalarPlace::Field { base, span, .. } => {
                if let Some(declaration) = self.nodes.module_place_value(place) {
                    self.observe(Some(declaration), self.site(*span))
                } else {
                    self.place(base)
                }
            },
            ScalarPlace::Index { base, index, .. } => Path::Sequence(vec![self.place(base), self.expression(index)]),
            ScalarPlace::Dereference { pointer, .. } => self.expression(pointer),
        }
    }
    fn attempt_test(&self, expression: &ScalarExpression) -> Option<(ReferenceBindingId, bool)> {
        let ScalarExpression::Binary { operator, left, right, .. } = expression else { return None; };
        let present_if_true = match operator {
            BinaryOperator::Equal => false,
            BinaryOperator::NotEqual => true,
            _ => return None,
        };
        for (address, null) in [(left.as_ref(), right.as_ref()), (right.as_ref(), left.as_ref())] {
            let ScalarExpression::CheckedAddress { place, .. } = address else { continue; };
            if !self.nodes.is_exact_null(null) { continue; }
            let Some(root) = self.nodes.module_place_value(place) else { continue; };
            let binding = module_binding(&root);
            if self.attempts.contains(&binding) { return Some((binding, present_if_true)); }
        }
        None
    }
    fn condition(&self, condition: &ScalarExpression, selected: bool) -> Path {
        use ScalarExpression::*;
        match condition {
            Boolean { value, .. } if *value != selected => Path::Terminate,
            Unary { operator: super::UnaryOperator::LogicalNot, operand, .. } => self.condition(operand, !selected),
            Binary { operator: operator @ (BinaryOperator::And | BinaryOperator::Or), left, right, .. } => {
                let and = matches!(operator, BinaryOperator::And);
                if and == selected {
                    Path::Sequence(vec![self.condition(left, selected), self.condition(right, selected)])
                } else {
                    Path::Alternatives(vec![self.condition(left, selected),
                        Path::Sequence(vec![self.condition(left, !selected), self.condition(right, selected)])])
                }
            }
            _ => {
                let mut order = vec![self.expression(condition)];
                if let Some((binding, present_if_true)) = self.attempt_test(condition) {
                    let imported = binding.source != self.region.source;
                    order.push(Path::Assume { binding, succeeded: selected == present_if_true, imported });
                }
                Path::Sequence(order)
            }
        }
    }
    fn expression(&self, value: &ScalarExpression) -> Path {
        use ScalarExpression::*;
        match value {
            Integer { .. } | InvalidInteger { .. } | Float { .. } | InvalidFloat { .. }
            | Boolean { .. } | Char { .. } | Utf8 { .. } | CallableLiteral(_)
            | AnonymousCallable { .. } | RuntimeMatch(_) | Contextual { .. } => Path::Sequence(Vec::new()),
            Assignment(assignment) => self.assignment(assignment),
            Match { scrutinee, arms, .. } => Path::Sequence(vec![self.expression(scrutinee),
                Path::Alternatives(arms.iter().map(|arm| self.block(&arm.body)).collect())]),
            EnumConstructor { arguments, .. } | ArrayLiteral { elements: arguments, .. } => {
                Path::Sequence(arguments.iter().map(|argument| self.expression(argument)).collect())
            }
            StructLiteral { fields, .. } => Path::Sequence(fields.iter().flat_map(|field| {
                field.allocator.iter().chain(std::iter::once(&field.value)).map(|part| self.expression(part))
            }).collect()),
            Name { span, .. } => self.observe(self.nodes.named_module_value(value), self.site(*span)),
            Member { span, .. } => {
                let declaration = self.nodes.member(value).ok().and_then(|member| match member.identity {
                    InitializationMember::Field { receiver: InitializationStorage::Module(declaration), .. } => Some(self.site(*declaration)),
                    InitializationMember::Module { declaration, .. } => Some(declaration.clone()),
                    _ => None,
                });
                self.observe(declaration, self.site(*span))
            }
            ValueField { receiver, indices, .. } => Path::Sequence(std::iter::once(self.expression(receiver))
                .chain(indices.iter().map(|index| self.expression(index))).collect()),
            CheckedAddress { place, .. }
                if matches!(place, ScalarPlace::Name { .. })
                    || self.nodes.module_place_value(place).as_ref().map(module_binding)
                        .is_some_and(|binding| self.attempts.contains(&binding)) => Path::Sequence(Vec::new()),
            RawAddress { place, .. } | CheckedAddress { place, .. } |
            Dereference { place, .. } | IndexedRead { place, .. } => self.place(place),
            GeneratedArray { factory, count, .. } => Path::Sequence(vec![self.expression(factory), self.expression(count)]),
            IndexedCall { place, arguments, .. } => Path::Sequence(std::iter::once(self.place(place))
                .chain(arguments.iter().map(|argument| self.expression(argument))).collect()),
            IndexedInvoke { selected, arguments, .. } => Path::Sequence(std::iter::once(self.expression(selected))
                .chain(arguments.iter().map(|argument| self.expression(argument))).collect()),
            Binary { operator: BinaryOperator::And | BinaryOperator::Or, .. } => {
                Path::Alternatives(vec![self.condition(value, true), self.condition(value, false)])
            }
            Binary { left, right, .. } => Path::Sequence(vec![self.expression(left), self.expression(right)]),
            Unary { operand, .. } => self.expression(operand),
            Call { arguments, .. } => {
                let mut order = arguments.iter().map(|argument| self.expression(argument)).collect::<Vec<_>>();
                match self.nodes.target(value) {
                    Ok(ModuleInitializationCallTarget::Core(CoreOperationId::SystemPanic)) =>
                        order.push(Path::Terminate),
                    Ok(ModuleInitializationCallTarget::Core(CoreOperationId::Free)) => {
                        if let [CheckedAddress { place, .. }] = arguments.as_slice() {
                            if let Some(binding) = self.nodes.module_place_value(place).as_ref().map(module_binding)
                                .filter(|binding| self.attempts.contains(binding))
                            {
                                order.push(Path::Retire { binding, site: self.site(super::expression_span(value)) });
                            }
                        }
                    }
                    Ok(target) => {
                        if let Some(retirements) = self.module_retirements.for_initializer(&target) {
                            let affected = retirements.keys().filter(|binding| self.attempts.contains(binding))
                                .cloned().collect::<Vec<_>>();
                            if !affected.is_empty() { order.push(Path::PossibleRetirements(affected)); }
                        }
                    }
                    Err(_) => {}
                }
                Path::Sequence(order)
            }
            If { condition, then_branch, else_branch, .. } => Path::Alternatives(vec![
                Path::Sequence(vec![self.condition(condition, true), self.block(then_branch)]),
                Path::Sequence(vec![self.condition(condition, false), self.block(else_branch)]),
            ]),
            UnitIf { condition, then_branch, .. } => Path::Alternatives(vec![
                Path::Sequence(vec![self.condition(condition, true), self.block(then_branch)]),
                self.condition(condition, false),
            ]),
            Block(block) => self.block(block),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{module_binding, SourceIdentity};
    use wosy_syntax::ByteSpan;

    #[test]
    fn a_guard_narrows_only_the_actual_declared_attempt() {
        let source = SourceIdentity::new("p".into(), "p".into(), "src/main.w".into(), "r".into());
        let utterance = |start| SourceSpan::new(source.clone(), ByteSpan::new(start, start + 1));
        let declared = module_binding(&utterance(1));
        let some_other = module_binding(&utterance(2));
        let absent = Path::Sequence(vec![
            Path::Assume { binding: declared.clone(), succeeded: false, imported: false },
            Path::Terminate,
        ]);
        let present = Path::Sequence(vec![
            Path::Assume { binding: declared.clone(), succeeded: true, imported: false },
            Path::Read { binding: declared.clone(), site: utterance(3) },
        ]);
        let proof = Path::Sequence(vec![
            Path::Attempt { binding: declared.clone(), initialize: Box::new(Path::Sequence(vec![])) },
            Path::Alternatives(vec![absent, present]),
        ]);
        assert!(missing_materialization(&proof).is_empty());
        let unproved = Path::Sequence(vec![
            Path::Attempt { binding: declared.clone(), initialize: Box::new(Path::Sequence(vec![])) },
            Path::Assume { binding: some_other, succeeded: true, imported: false },
            Path::Read { binding: declared, site: utterance(4) },
        ]);
        assert_eq!(missing_materialization(&unproved), vec![utterance(4)]);
    }
}
