use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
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
    Iterate { generator: usize },
    Terminal,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticAssignmentSite {
    Expression { occurrence: usize },
    Block { block: usize, item: usize },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticFlowGuard {
    Next,
    Boolean { condition: usize, value: bool },
    Match { scrutinee: usize, index: usize, tag: Option<u32> },
    Iteration { generator: usize, more: bool },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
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

/// A structural CFG of authored execution, scoped to one prepared body.
/// Dispatch takes place at its authored module position; its target is
/// retrieved from the initializer query. Unknown call effects stay unknown.
pub(super) fn graph(
    structure: &reference::OccurrenceStructure,
    occurrences: &[reference::OccurrenceMetadata],
    startup: Option<&control::ModuleInitializationRegion>,
    is_terminal_call: impl Fn(usize) -> bool,
) -> SemanticFlow {
    use SemanticFlowGuard as Guard;
    use SemanticFlowPoint as Point;
    use SemanticNode as Node;
    use SemanticOperandRole as Role;

    let mut operands = BTreeMap::<Node, Vec<(Role, Node)>>::new();
    for operand in operand_graph(structure) {
        operands.entry(operand.parent).or_default().push((operand.role, operand.child));
    }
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
    let mut edges = Vec::new();
    let mut push = |from, to, guard| edges.push(SemanticFlowEdge { from, to, guard });
    for (ordinal, row) in occurrences.iter().enumerate() {
        let node = match row.role {
            reference::OccurrenceRole::Expression => Node::Expression(ordinal),
            reference::OccurrenceRole::Place => Node::Place(ordinal),
        };
        let children = operands.get(&node).map_or(&[][..], Vec::as_slice);
        let find = |wanted| children.iter().find(|(role, _)| *role == wanted).map(|(_, node)| *node);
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
                for (role, arm) in children {
                    let Role::MatchArm(index) = *role else { continue; };
                    let tag = structure.match_arms.get(&reference::OccurrenceOrdinal(ordinal))
                        .and_then(|tags| tags.get(index)).copied().flatten();
                    push(Point::Leave(scrutinee), Point::Enter(*arm), Guard::Match {
                        scrutinee: traversal(scrutinee), index, tag,
                    });
                    push(Point::Leave(*arm), eval, Guard::Next);
                }
            }
            SemanticOperation::GenerateArray => {
                let factory = find(Role::GeneratedArrayFactory).expect("prepared factory");
                let extent = find(Role::GeneratedArrayExtent).expect("prepared extent");
                push(begin, Point::Enter(factory), Guard::Next);
                push(Point::Leave(factory), Point::Enter(extent), Guard::Next);
                let iteration = Point::Iterate { generator: ordinal };
                push(Point::Leave(extent), iteration, Guard::Next);
                push(iteration, eval, Guard::Iteration { generator: ordinal, more: true });
                push(eval, iteration, Guard::Next);
                push(iteration, finish, Guard::Iteration { generator: ordinal, more: false });
                continue;
            }
            _ => {
                let mut ordered = children.iter().map(|(_, node)| *node).collect::<Vec<_>>();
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
        let mut children = BTreeMap::<usize, Vec<Node>>::new();
        for (role, child) in operands.get(&node).into_iter().flatten() {
            let item = match *role {
                Role::BindingRoot { item, .. } | Role::BindingAllocationLength { item, .. }
                | Role::BindingAllocator { item, .. } | Role::ExpressionItem { item }
                | Role::FinalOutput { item, .. } | Role::AssignmentRhs { item, .. }
                | Role::AssignmentDestination { item, .. } => item,
                // Shape-only placeholder; never an executed source expression.
                Role::QueryAllocationPlaceholder { .. } => continue,
                _ => unreachable!("prepared block child role"),
            };
            children.entry(item).or_default().push(*child);
        }

        let mut items = region.items.iter().map(|item| {
            let assignment = matches!(item.kind, control::BlockItemKind::Assignment { .. });
            (item.position, matches!(item.kind, control::BlockItemKind::Binding(_)) || assignment, false, assignment)
        }).collect::<Vec<_>>();
        if reference::BlockOrdinal(block) == structure.root {
            if let Some(startup) = startup {
                items.extend(startup.steps.iter().filter_map(|step|
                    matches!(&step.kind, control::ModuleInitializationStepKind::NamespaceDispatch { .. })
                        .then_some((step.item, false, true, false))
                ));
                items.sort_unstable_by_key(|entry| entry.0);
            }
        }
        for (item, installs, dispatch, assignment) in items {
            let start = if dispatch { Point::Dispatch { item } } else { Point::Item { block, item } };
            push(previous, start, Guard::Next);
            previous = start;
            if let Some(mut nodes) = children.remove(&item) {
                nodes.sort_unstable_by_key(|node| traversal(*node));
                for child in nodes {
                    push(previous, Point::Enter(child), Guard::Next);
                    previous = Point::Leave(child);
                }
            }
            if assignment {
                let previous_values = Point::PreviousValues(SemanticAssignmentSite::Block { block, item });
                push(previous, previous_values, Guard::Next);
                previous = previous_values;
            }
            if installs {
                let install = Point::Install { block, item };
                push(previous, install, Guard::Next);
                previous = install;
            }
        }
        push(previous, end, Guard::Next);
    }
    let root = Node::Block(structure.root.0);
    SemanticFlow { entry: Point::Enter(root), completion: Point::Leave(root), edges }
}
