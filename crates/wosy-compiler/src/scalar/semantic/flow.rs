use super::*;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum SemanticFlowPoint {
    Enter(SemanticNode),
    Execute(SemanticNode),
    Leave(SemanticNode),
    Item { block: usize, item: usize },
    /// An allocator/extent evaluation belongs to a binding before it commits.
    /// This event does not decide whether lowering materializes storage.
    Install { block: usize, item: usize },
    Dispatch { item: usize },
    PreviousValues(SemanticAssignmentSite),
    MaterializeBinding { block: usize, item: usize },
    MaterializeGenerator { occurrence: usize },
    MaterializationFailed { block: usize, item: usize },
    Iterate { generator: usize },
    /// Resolve a direct target or capture the selected callable value before
    /// argument evaluation can mutate its binding, place, or field.
    SelectInvocation { occurrence: usize },
    AnalysisGate { occurrence: usize, condition: usize },
    AnalysisReport { occurrence: usize, output: usize },
    Terminal,
    /// Qualified contextual array storage is acquired before literal
    /// elements, or after the evaluated factory and extent for a generator.
    MaterializeQualifiedArray { value: usize },
    PublishQualifiedArray { value: usize },
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SemanticAssignmentSite {
    Expression { occurrence: usize },
    Block { block: usize, item: usize },
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum SemanticFlowGuard {
    Next,
    Boolean { condition: usize, value: bool },
    Match { scrutinee: usize, index: usize, tag: Option<u32> },
    Iteration { generator: usize, more: bool },
    Materialized { success: bool },
    Analysis { reporting: bool },
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct SemanticFlowEdge {
    pub from: SemanticFlowPoint,
    pub to: SemanticFlowPoint,
    pub guard: SemanticFlowGuard,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticFlow {
    pub entry: SemanticFlowPoint,
    pub completion: SemanticFlowPoint,
    pub edges: Vec<SemanticFlowEdge>,
}

/// Exact association used by both Prepare's flow edges and the consumer
/// that observes the actual destination and allocation protocol.
pub(super) fn generator_materializations(structure: &reference::OccurrenceStructure)
    -> impl Iterator<Item = (usize, usize, usize)> + '_
{
    use control::BindingMaterialization as Storage;
    structure.blocks.iter().enumerate().flat_map(move |(block, region)| {
        region.items.iter().filter_map(move |item| {
            let control::BlockItemKind::Binding(binding) = &item.kind else { return None; };
            if binding.materialization != Storage::GeneratedArray { return None; }
            let key = (reference::OccurrenceParent::Block(reference::BlockOrdinal(block)),
                SemanticOperandRole::BindingRoot { item: item.position, output: 0 });
            let reference::OccurrenceNode::Expression(generator) = structure.edges.get(&key)? else { return None; };
            Some((generator.0, block, item.position))
        })
    })
}

/// A structural CFG of authored execution, scoped to one prepared body.
/// Dispatch takes place at its authored module position; its target is
/// retrieved from the initializer query. Unknown call effects stay unknown.
pub(super) fn graph(
    structure: &reference::OccurrenceStructure,
    occurrences: &[reference::OccurrenceMetadata],
    startup: Option<&control::ModuleInitializationRegion>,
    is_terminal_call: impl Fn(usize) -> bool,
) -> SemanticFlow {
    use control::BindingMaterialization as Storage;
    use SemanticFlowGuard as Guard;
    use SemanticFlowPoint as Point;
    use SemanticNode as Node;
    use SemanticOperandRole as Role;

    // Expression and place occurrences share the Prepare traversal counter:
    // direct operands inherit exact order, including interleaved fields and
    // their allocators. Only control regions have direct block children and
    // those are connected explicitly below, never sorted into a sequence.
    fn traversal(node: Node) -> usize {
        match node {
            Node::Expression(ordinal) | Node::Place(ordinal) => ordinal,
            Node::Block(ordinal) => ordinal,
        }
    }
    let fallible_generators = generator_materializations(structure)
        .map(|(generator, _, _)| generator).collect::<HashSet<_>>();
    let mut edges = Vec::new();
    let mut push = |from, to, guard| edges.push(SemanticFlowEdge { from, to, guard });
    for (ordinal, row) in occurrences.iter().enumerate() {
        // The magnitude in a signed literal is a source occurrence only.
        // Prepare deliberately gives it no independently executable type.
        if structure.folded_expressions.contains_key(&reference::OccurrenceOrdinal(ordinal)) { continue; }
        let node = match row.role {
            reference::OccurrenceRole::Expression => Node::Expression(ordinal),
            reference::OccurrenceRole::Place => Node::Place(ordinal),
        };
        let children = || operand_row(structure, node).iter().filter(|operand| !matches!(operand.child,
            Node::Expression(child) if structure.folded_expressions.contains_key(&reference::OccurrenceOrdinal(child))));
        let find = |wanted| children().find(|row| row.role == wanted).map(|row| row.child);
        let begin = Point::Enter(node);
        let eval = Point::Execute(node);
        let finish = Point::Leave(node);
        match row.operation {
            SemanticOperation::SelectValue | SemanticOperation::SelectUnit => {
                let predicate = find(Role::Condition).expect("prepared predicate");
                let yes = find(Role::ThenBranch).expect("prepared true block");
                push(begin, Point::Enter(predicate), Guard::Next);
                push(Point::Leave(predicate), Point::Enter(yes), Guard::Boolean {
                    condition: traversal(predicate), value: true,
                });
                push(Point::Leave(yes), eval, Guard::Next);
                let other = find(Role::ElseBranch);
                push(Point::Leave(predicate), other.map_or(eval, Point::Enter), Guard::Boolean {
                    condition: traversal(predicate), value: false,
                });
                if let Some(no) = other {
                    push(Point::Leave(no), eval, Guard::Next);
                }
            }
            SemanticOperation::Binary(op @ (BinaryOperator::And | BinaryOperator::Or)) => {
                let left = find(Role::BinaryLeft).expect("prepared left operand");
                let right = find(Role::BinaryRight).expect("prepared right operand");
                let evaluates = op == BinaryOperator::And;
                push(begin, Point::Enter(left), Guard::Next);
                push(Point::Leave(left), Point::Enter(right), Guard::Boolean {
                    condition: traversal(left), value: evaluates,
                });
                push(Point::Leave(left), eval, Guard::Boolean {
                    condition: traversal(left), value: !evaluates,
                });
                push(Point::Leave(right), eval, Guard::Next);
            }
            SemanticOperation::Match => {
                let scrutinee = find(Role::MatchScrutinee).expect("prepared match scrutinee");
                push(begin, Point::Enter(scrutinee), Guard::Next);
                for row in children() {
                    let Role::MatchArm(index) = row.role else { continue; };
                    let arm = row.child;
                    let tag = structure.match_arms.get(&reference::OccurrenceOrdinal(ordinal))
                        .and_then(|tags| tags.get(index)).copied().flatten();
                    push(Point::Leave(scrutinee), Point::Enter(arm), Guard::Match {
                        scrutinee: traversal(scrutinee), index, tag,
                    });
                    push(Point::Leave(arm), eval, Guard::Next);
                }
            }
            SemanticOperation::InvokeName | SemanticOperation::InvokePlace => {
                let selected = Point::SelectInvocation { occurrence: ordinal };
                if let Some(place) = find(Role::IndexedCallablePlace) {
                    push(begin, Point::Enter(place), Guard::Next);
                    push(Point::Leave(place), selected, Guard::Next);
                } else {
                    push(begin, selected, Guard::Next);
                }
                let condition = find(Role::CallArgument(0));
                let output = find(Role::CallArgument(1));
                if let (Some(test @ Node::Expression(condition)), Some(record @ Node::Expression(output))) = (condition, output) {
                    if structure.analysis_contracts.contains(&reference::OccurrenceOrdinal(ordinal)) {
                        let gate = Point::AnalysisGate { occurrence: ordinal, condition };
                        let report = Point::AnalysisReport { occurrence: ordinal, output };
                        push(selected, Point::Enter(test), Guard::Next);
                        push(Point::Leave(test), gate, Guard::Next);
                        push(gate, finish, Guard::Analysis { reporting: false });
                        push(gate, Point::Enter(record), Guard::Analysis { reporting: true });
                        push(Point::Leave(record), report, Guard::Next);
                        continue;
                    }
                }
                let mut previous = selected;
                for argument in children().filter(|row| matches!(row.role, Role::CallArgument(_))) {
                    push(previous, Point::Enter(argument.child), Guard::Next);
                    previous = Point::Leave(argument.child);
                }
                push(previous, eval, Guard::Next);
            }
            SemanticOperation::ConstructArray if qualified_array_context(structure, occurrences).contains_key(&ordinal) => {
                let acquire = Point::MaterializeQualifiedArray { value: ordinal };
                push(begin, acquire, Guard::Next);
                push(acquire, Point::Terminal, Guard::Materialized { success: false });
                let mut ordered = children().filter_map(|row| match row.role {
                    Role::AggregateElement(slot) => Some((slot, row.child)), _ => None,
                }).collect::<Vec<_>>();
                ordered.sort_unstable_by_key(|(slot, _)| *slot);
                let mut previous = acquire;
                let mut guard = Guard::Materialized { success: true };
                for (_, child) in ordered {
                    push(previous, Point::Enter(child), guard);
                    previous = Point::Leave(child);
                    guard = Guard::Next;
                }
                push(previous, eval, guard);
            }
            SemanticOperation::GenerateArray => {
                let factory = find(Role::GeneratedArrayFactory).expect("prepared factory");
                let extent = find(Role::GeneratedArrayExtent).expect("prepared extent");
                push(begin, Point::Enter(factory), Guard::Next);
                push(Point::Leave(factory), Point::Enter(extent), Guard::Next);
                let iteration = Point::Iterate { generator: ordinal };
                if fallible_generators.contains(&ordinal) {
                    let attempt = Point::MaterializeGenerator { occurrence: ordinal };
                    push(Point::Leave(extent), attempt, Guard::Next);
                    push(attempt, iteration, Guard::Materialized { success: true });
                    push(attempt, finish, Guard::Materialized { success: false });
                } else if qualified_array_context(structure, occurrences).contains_key(&ordinal) {
                    let acquire = Point::MaterializeQualifiedArray { value: ordinal };
                    push(Point::Leave(extent), acquire, Guard::Next);
                    push(acquire, iteration, Guard::Materialized { success: true });
                    push(acquire, Point::Terminal, Guard::Materialized { success: false });
                } else {
                    push(Point::Leave(extent), iteration, Guard::Next);
                }
                push(iteration, eval, Guard::Iteration { generator: ordinal, more: true });
                push(eval, iteration, Guard::Next);
                push(iteration, finish, Guard::Iteration { generator: ordinal, more: false });
                continue;
            }
            _ => {
                let mut ordered = children().map(|row| row.child).collect::<Vec<_>>();
                ordered.sort_unstable_by_key(|node| traversal(*node));
                let mut previous = begin;
                for child in ordered {
                    push(previous, Point::Enter(child), Guard::Next);
                    previous = Point::Leave(child);
                }
                if matches!(row.operation, SemanticOperation::Assign(_)) {
                    let previous_values = Point::PreviousValues(SemanticAssignmentSite::Expression { occurrence: ordinal });
                    push(previous, previous_values, Guard::Next);
                    previous = previous_values;
                }
                push(previous, eval, Guard::Next);
            }
        }
        push(eval, if is_terminal_call(ordinal) { Point::Terminal } else { finish }, Guard::Next);
    }

    for (block, region) in structure.blocks.iter().enumerate() {
        let node = Node::Block(block);
        let begin = Point::Enter(node);
        let end = Point::Leave(node);
        let mut previous = begin;
        let mut children = BTreeMap::<usize, Vec<(Role, Node)>>::new();
        for row in operand_row(structure, node) {
            let item = match row.role {
                Role::BindingRoot { item, .. } | Role::BindingAllocationLength { item, .. }
                | Role::BindingAllocator { item, .. } | Role::ExpressionItem { item }
                | Role::FinalOutput { item, .. } | Role::AssignmentRhs { item, .. }
                | Role::AssignmentDestination { item, .. } => item,
                // Shape-only placeholder; never an executed source expression.
                Role::QueryAllocationPlaceholder { .. } => continue,
                _ => unreachable!("prepared block child role"),
            };
            children.entry(item).or_default().push((row.role, row.child));
        }

        let mut items = region.items.iter().map(|item| {
            let assignment = matches!(item.kind, control::BlockItemKind::Assignment { .. });
            let materialize = match &item.kind {
                control::BlockItemKind::Binding(binding) => Some(binding.materialization),
                _ => None,
            };
            (item.position, materialize, false, assignment)
        }).collect::<Vec<_>>();
        if reference::BlockOrdinal(block) == structure.root {
            if let Some(startup) = startup {
                items.extend(startup.steps.iter().filter_map(|step|
                    matches!(&step.kind, control::ModuleInitializationStepKind::NamespaceDispatch { .. })
                        .then_some((step.item, None, true, false))
                ));
                items.sort_unstable_by_key(|entry| entry.0);
            }
        }
        for (item, storage, dispatch, assignment) in items {
            let start = if dispatch { Point::Dispatch { item } } else { Point::Item { block, item } };
            push(previous, start, Guard::Next);
            previous = start;
            let install = Point::Install { block, item };
            let mut nodes = children.remove(&item).unwrap_or_default();
            nodes.sort_unstable_by_key(|(_, node)| traversal(*node));
            if storage == Some(Storage::BeforeInitializer) {
                let (prefix, outputs): (Vec<_>, Vec<_>) = nodes.into_iter().partition(|(role, _)| {
                    matches!(role, Role::BindingAllocator { .. } | Role::BindingAllocationLength { .. })
                });
                for (_, child) in prefix {
                    push(previous, Point::Enter(child), Guard::Next);
                    previous = Point::Leave(child);
                }
                let attempt = Point::MaterializeBinding { block, item };
                let failed = Point::MaterializationFailed { block, item };
                push(previous, attempt, Guard::Next);
                push(attempt, failed, Guard::Materialized { success: false });
                push(failed, install, Guard::Next);
                previous = attempt;
                let mut guard = Guard::Materialized { success: true };
                for (_, child) in outputs {
                    push(previous, Point::Enter(child), guard);
                    previous = Point::Leave(child);
                    guard = Guard::Next;
                }
                push(previous, install, guard);
                previous = install;
                continue;
            }
            for (_, child) in nodes {
                push(previous, Point::Enter(child), Guard::Next);
                previous = Point::Leave(child);
            }
            if assignment {
                let previous_values = Point::PreviousValues(SemanticAssignmentSite::Block { block, item });
                push(previous, previous_values, Guard::Next);
                previous = previous_values;
            }
            if assignment || storage.is_some() {
                push(previous, install, Guard::Next);
                previous = install;
            }
        }
        push(previous, end, Guard::Next);
    }
    let root = Node::Block(structure.root.0);
    // A fixed-array widening evaluates the source first. Keep its ordinary
    // Leave for actual value/return arrivals, then acquire and publish the
    // widened value before the enclosing operand can proceed.
    let widened = qualified_array_context(structure, occurrences).keys().copied()
        .filter(|value| qualified_fixed_widening(structure, occurrences, *value).is_some())
        .collect::<BTreeSet<_>>();
    if !widened.is_empty() {
        for edge in &mut edges {
            if let Point::Leave(Node::Expression(value)) = edge.from {
                if widened.contains(&value) { edge.from = Point::PublishQualifiedArray { value }; }
            }
        }
        for value in widened {
            let enter = Point::MaterializeQualifiedArray { value };
            edges.extend([
                SemanticFlowEdge { from: Point::Leave(Node::Expression(value)), to: enter, guard: Guard::Next },
                SemanticFlowEdge { from: enter, to: Point::PublishQualifiedArray { value },
                    guard: Guard::Materialized { success: true } },
                SemanticFlowEdge { from: enter, to: Point::Terminal, guard: Guard::Materialized { success: false } },
            ]);
        }
    }
    SemanticFlow { entry: Point::Enter(root), completion: Point::Leave(root), edges }
}
