//! Proof expressions reuse the ordinary frontend type rules. Check-only
//! constructs get typed local definitions during inference, but these
//! definitions do not enter executable IR or stand for any logical fact.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use rowan::{GreenNodeBuilder, Language, NodeOrToken};
use wosy_syntax::WosyLanguage;

use super::*;
use super::specializations::ProofTypeArguments;
use super::super::{
    derive_expression, derive_type, expect_module_type, expression_type_in_module_expected,
    ScalarAssignment, ScalarBinding, ScalarBindingOutput, ScalarBindingOutputOrigin, ScalarBlock, ScalarBlockItem, ScalarOutput, ScalarOutputSequence, ScalarOutputValue, ScalarReferenceMutability, ScalarOverloadSelection,
    is_integer_type, validate_module_generic_type, BinaryOperator, ScalarAssignmentOwners, ScalarDeclarationEnvironment, ScalarExpression,
    ScalarGenericParameter, ScalarInferenceBuilder, ScalarItem, ScalarModuleTyping, ScalarOverloadEnvironment, ScalarTypingView, CoreOperationId, SemanticConstant, SemanticOperation, ScalarFieldReference, ScalarPlace, ScalarStructFieldId, scalar_place_target_span, span_of,
};
use super::super::{overload_argument_from_actual, resolve_overload_candidates, OverloadReceivers, ScalarOverloadArgument};
use super::super::inference::PreparationOccurrenceTyping;
use super::super::typecheck::{match_enum_access, match_payload_type};
use super::super::resolution::{module_nominal_types, resolve_expression_types_project, resolve_module_item_places, resolve_scoped_type_in_project};

#[derive(Clone, Default)]
struct Scope {
    types: BTreeMap<String, ScalarType>,
    parameters: BTreeMap<String, PreparedProofInput>,
    /// Lexical declaration/pattern slots used only for rewrite occurrence
    /// comparison, not parameters of the prepared execution region.
    lexical_reads: BTreeMap<String, (ByteSpan, usize)>,
    enclosing_proof: Option<ByteSpan>,
    lexical_requests: BTreeMap<String, BTreeSet<String>>,
}
impl Scope {
    fn insert(&mut self, name: String, ty: ScalarType, parameter: PreparedProofInput) {
        self.lexical_reads.remove(&name);
        self.parameters.insert(name.clone(), parameter);
        self.types.insert(name, ty);
    }
    fn request_lexical_scopes(&self, inference: &mut ScalarInferenceBuilder<'_>) {
        for (marker, wanted) in &self.lexical_requests {
            inference.request_proof_lexical_scope(marker, wanted.iter().cloned());
        }
    }

    fn extend(&mut self, names: &[String], types: &[ScalarType], positions: impl Fn(usize) -> PreparedProofInput) {
        for (index, (name, ty)) in names.iter().zip(types).enumerate() { self.insert(name.clone(), ty.clone(), positions(index)); }
    }
}

pub(super) struct LogicalProofAbi {
    declaration: usize,
    arity: usize,
    output_arity: usize,
    prepared: Vec<Vec<ScalarType>>,
    generic: Vec<(Vec<ScalarGenericParameter>, Vec<ScalarType>)>,
    declared_overload: Option<(SourceIdentity, String)>,
}

pub(super) type ProofNamespace = HashMap<(SourceIdentity, String), LogicalProofAbi>;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PreparedProofUse {
    pub span: ByteSpan,
    pub declaration_source: SourceIdentity,
    pub proof_name: String,
    /// Exact declaration position in this Prepared snapshot only.
    pub declaration_ordinal: usize,
    pub arguments: Vec<usize>,
}

/// Typed operation recorded for a term. Indices of nested nodes are local to
/// the current proof snapshot; spans are diagnostics, not reuse keys.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PreparedProofPlan {
    pub applicability: Option<usize>,
    /// One entry per declared forall, with its optional domain condition.
    pub universal_domains: Vec<Option<usize>>,
    pub conclusion: usize,
    pub decreases: Vec<usize>,
    pub steps: Vec<PreparedProofStep>,
}

impl PreparedProofPlan {
    /// Prefix shows keep the original outstanding goal. Neither a second
    /// rewrite nor a nested context is selected by this narrow reader.
    pub(in crate::scalar) fn final_rewrite_after_shows(&self) -> Option<(usize, usize)> {
        let (last, prefix) = self.steps.split_last()?;
        let PreparedProofRule::Rewrite { equality, context } = last.rule else { return None; };
        prefix.iter().all(|s| matches!(s.rule, PreparedProofRule::Show(_))).then_some((equality, context))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PreparedProofStep {
    pub span: ByteSpan,
    pub rule: PreparedProofRule,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PreparedProofRule {
    Show(usize),
    Use(usize),
    Rewrite { equality: usize, context: usize },
    Witness(usize),
    If { condition: usize, then_steps: Vec<PreparedProofStep>, else_steps: Vec<PreparedProofStep> },
    Match { scrutinee: usize, arms: Vec<PreparedProofArm> },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PreparedProofArm {
    pub span: ByteSpan,
    pub tag: u32,
    pub access: Option<ScalarReferenceMutability>,
    pub parameters: Vec<String>,
    pub steps: Vec<PreparedProofStep>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PreparedProofTermType {
    pub span: ByteSpan,
    pub evaluation: PreparedProofTermEvaluation,
    pub ty: ScalarType,
    pub graph: ProofTypedNode,
}

/// A rewrite term keeps the actual authored equality operation. Check
/// observes its operands at that operation, alongside its original Bool
/// result, so a replacement cannot rerun either operand.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PreparedProofTermEvaluation {
    Value,
    RewriteEqualityOperands,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofLogicalBinding {
    Entry { expression: usize },
    Existential {
        name: String,
        binder: ByteSpan,
        ty: ScalarType,
        domain: Option<usize>,
        predicate: usize,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofTypedNode {
    pub span: ByteSpan,
    pub ty: Option<ScalarType>,
    pub form: ProofTypedForm,
}

impl ProofTypedNode {
    /// Identify existential binders among possible result expressions.
    /// The executed branch must still provide a receipt for its binder;
    /// mere syntactic presence never validates a witness.
    pub(in crate::scalar) fn witness_binders(&self) -> Option<Vec<(ByteSpan, &ScalarType)>> {
        fn collect<'a>(node: &'a ProofTypedNode, binders: &mut Vec<(ByteSpan, &'a ScalarType)>) -> bool {
            match &node.form {
                ProofTypedForm::Logical(ProofLogicalBinding::Existential { binder, ty, .. })
                | ProofTypedForm::FilledExistential { binder, ty, .. } => {
                    binders.push((*binder, ty));
                    true
                }
                ProofTypedForm::ExpressionBlock { terminated, expressions, .. }
                    if terminated.last() == Some(&false) =>
                        expressions.last().is_some_and(|tail| collect(tail, binders)),
                ProofTypedForm::Apply { operation: SemanticOperation::SelectValue, operands } => {
                    let [condition, left, right] = operands.as_slice() else { return false; };
                    match condition.form {
                        ProofTypedForm::Constant(SemanticConstant::Boolean(true)) => collect(left, binders),
                        ProofTypedForm::Constant(SemanticConstant::Boolean(false)) => collect(right, binders),
                        _ => {
                            let left = collect(left, binders);
                            collect(right, binders) || left
                        },
                    }
                }
                ProofTypedForm::MatchShape { arms, .. } =>
                    arms.iter().fold(false, |found, arm| collect(arm, binders) || found),
                ProofTypedForm::MatchArmShape { body, .. } => collect(body, binders),
                _ => false,
            }
        }
        let mut binders = Vec::new();
        collect(self, &mut binders).then_some(binders)
    }

    /// A prepared comparison, negation, or Boolean literal is not an
    /// existential goal. A call or unresolved logical term is different:
    /// return false, leaving the verifier to determine its actual shape.
    pub(in crate::scalar) fn definitely_nonexistential_goal(&self) -> bool {
        use crate::{BinaryOperator as Bin, UnaryOperator as Un};
        matches!(&self.transparent_goal().form,
            ProofTypedForm::Constant(SemanticConstant::Boolean(_)) | ProofTypedForm::Apply {
                operation: SemanticOperation::Binary(Bin::Equal | Bin::NotEqual | Bin::Less
                    | Bin::LessEqual | Bin::Greater | Bin::GreaterEqual)
                    | SemanticOperation::Unary(Un::LogicalNot),
                ..
            })
    }

    /// An unadorned block with one final expression changes neither the
    /// proof goal nor its lexical inputs. Do not skip an instruction,
    /// unsafe boundary, or a non-literal branch while exposing the goal.
    pub(in crate::scalar) fn transparent_goal(&self) -> &Self {
        let mut goal = self;
        loop {
            goal = match &goal.form {
                ProofTypedForm::ExpressionBlock { unsafe_context: false, terminated, expressions } => {
                    let ([false], [expression]) = (terminated.as_slice(), expressions.as_slice())
                        else { return goal; };
                    expression
                }
                ProofTypedForm::Apply { operation: SemanticOperation::SelectValue, operands } => {
                    let [condition, when_true, when_false] = operands.as_slice() else { return goal; };
                    match condition.form {
                        ProofTypedForm::Constant(SemanticConstant::Boolean(true)) => when_true,
                        ProofTypedForm::Constant(SemanticConstant::Boolean(false)) => when_false,
                        _ => return goal,
                    }
                }
                _ => return goal,
            };
        }
    }
}

/// Occurrence identity used only for structural proof rewriting. Actual
/// evaluation of the invocation goes through the prepared invocation query.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofInvocationShape {
    pub name: String,
    pub receiver: Option<String>,
    pub binding: Option<PreparedProofInput>,
    pub lexical_binding: Option<(ByteSpan, usize)>,
    pub type_arguments: Vec<ScalarType>,
    pub overload: Option<ScalarOverloadSelection>,
    pub overload_origin: Option<(usize, usize)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofTypedForm {
    Constant(SemanticConstant),
    Read(String),
    LexicalRead { binder: ByteSpan, position: usize },
    Bound(PreparedProofInput),
    Logical(ProofLogicalBinding),
    /// A structurally filled existential goal. The original executable
    /// context remains in the same prepared term/regions; this shape is
    /// solely for matching goals on a subsequent rewrite.
    FilledExistential {
        name: String,
        binder: ByteSpan,
        ty: ScalarType,
        domain: Option<Box<ProofTypedNode>>,
        predicate: Box<ProofTypedNode>,
    },
    Apply { operation: SemanticOperation, operands: Vec<ProofTypedNode> },
    ReadMember { receiver: String, name: String, enum_tag: Option<u32> },
    ExpressionBlock { unsafe_context: bool, terminated: Vec<bool>, expressions: Vec<ProofTypedNode> },
    LexicalCallable {
        declaration: Option<(ByteSpan, String, ScalarType, Vec<String>)>,
        formals: ByteSpan,
        parameters: Vec<String>,
        body: Box<ProofTypedNode>,
    },
    BindShape {
        binder: ByteSpan,
        receivers: Vec<(String, ScalarType, bool, bool)>,
        origin: ScalarBindingOutputOrigin,
        fallible: bool,
        allocated: bool,
        operands: Vec<ProofTypedNode>,
    },
    AssignShape { operator: Option<BinaryOperator>, targets: Vec<ProofTypedNode>, values: Vec<ProofTypedNode> },
    PlaceField { name: Option<String>, resolved: Option<ScalarStructFieldId>, receiver: Box<ProofTypedNode> },
    MatchShape { scrutinee: Box<ProofTypedNode>, arms: Vec<ProofTypedNode> },
    MatchArmShape { binder: ByteSpan, variant: String, tag: Option<u32>, names: Vec<String>, body: Box<ProofTypedNode> },
    StructFields { names: Vec<(String, bool)>, operands: Vec<ProofTypedNode> },
    Invoke { callee: ProofInvocationShape, operands: Vec<ProofTypedNode> },
    IndexedInvoke { place: Box<ProofTypedNode>, operands: Vec<ProofTypedNode> },
    ValueField { name: String, receiver: Box<ProofTypedNode>, indices: Vec<ProofTypedNode> },
    EnumConstruct { enumeration: String, variant: String, operands: Vec<ProofTypedNode> },
    Index { array: Box<ProofTypedNode>, index: Box<ProofTypedNode> },
    Dereference { pointer: Box<ProofTypedNode>, raw_explicit: bool },
    Core { operation: CoreOperationId, type_arguments: Vec<ScalarType>, operands: Vec<ProofTypedNode> },
    /// This structure comes exclusively from the authoritative prepared
    /// region until it has a proof-specific structural selector.
    Structured(SemanticOperation),
}

fn scoped_read(scope: &Scope, name: &str) -> ProofTypedForm {
    if let Some(&(binder, position)) = scope.lexical_reads.get(name) {
        return ProofTypedForm::LexicalRead { binder, position };
    }
    scope.parameters.get(name).map(|binding| ProofTypedForm::Bound(binding.clone()))
        .unwrap_or_else(|| ProofTypedForm::Read(name.into()))
}

fn projected_place(
    place: &ScalarPlace, occurrence: &PreparationOccurrenceTyping,
    scope: &Scope, special: &HashMap<String, ProofLogicalBinding>, base: u32,
) -> Option<ProofTypedNode> {
    let ty = occurrence.place_type(place);
    let span = shifted(scalar_place_target_span(place), base);
    let form = match place {
        ScalarPlace::Name { name, .. } => scoped_read(scope, name),
        ScalarPlace::Field { base: receiver, field, .. } => {
            let (name, resolved) = match field {
                ScalarFieldReference::Unresolved { name, .. } => (Some(name.clone()), None),
                ScalarFieldReference::Resolved(id) => (None, Some(id.clone())),
            };
            ProofTypedForm::PlaceField { name, resolved,
                receiver: Box::new(projected_place(receiver, occurrence, scope, special, base)?),
            }
        }
        ScalarPlace::Dereference { pointer, raw_explicit, .. } => ProofTypedForm::Dereference {
            pointer: Box::new(form_for(pointer, occurrence, scope, special, base)), raw_explicit: *raw_explicit,
        },
        ScalarPlace::Index { base: array, index, .. } => ProofTypedForm::Index {
            array: Box::new(projected_place(array, occurrence, scope, special, base)?),
            index: Box::new(form_for(index, occurrence, scope, special, base)),
        },
    };
    Some(ProofTypedNode { span, ty, form })
}

fn assignment_form(
    assignment: &ScalarAssignment, occurrence: &PreparationOccurrenceTyping, scope: &Scope,
    special: &HashMap<String, ProofLogicalBinding>, base: u32,
) -> Option<ProofTypedForm> {
    let targets = assignment.targets.iter().map(|target|
        projected_place(&target.place, occurrence, scope, special, base)).collect::<Option<Vec<_>>>()?;
    let values = assignment.values.iter().map(|value| form_for(value, occurrence, scope, special, base)).collect();
    Some(ProofTypedForm::AssignShape { operator: assignment.compound.as_ref().map(|compound| compound.operator), targets, values })
}

fn binding_form(
    binding: &ScalarBinding, occurrence: &PreparationOccurrenceTyping, scope: &mut Scope,
    special: &HashMap<String, ProofLogicalBinding>, base: u32,
) -> ProofTypedNode {
    let binder = shifted(binding.span, base);
    let mut operands = Vec::new();
    for (position, receiver) in binding.receivers.iter().enumerate() {
        for control in receiver.allocator.iter().chain(&receiver.allocation_length) {
            operands.push(form_for(control, occurrence, scope, special, base));
        }
        if let ScalarBindingOutput::Evaluate(value) = binding.output_source(position) {
            operands.push(form_for(value, occurrence, scope, special, base));
        }
    }
    // Receivers are not visible in their own initializer. The typed binding
    // installs all slots together at the ordinary block sequence point.
    for (position, receiver) in binding.receivers.iter().enumerate() {
        if receiver.name != "_" {
            scope.parameters.remove(&receiver.name);
            scope.lexical_reads.insert(receiver.name.clone(), (binder, position));
        }
    }
    ProofTypedNode { span: binder, ty: None, form: ProofTypedForm::BindShape {
        binder,
        receivers: binding.receivers.iter().map(|receiver|
            (receiver.name.clone(), receiver.ty.clone(), receiver.allocator.is_some(), receiver.allocation_length.is_some())
        ).collect(),
        origin: binding.output_origin.clone(), fallible: binding.fallible_allocation_span.is_some(),
        allocated: binding.is_allocation, operands,
    } }
}

fn block_form(
    block: &ScalarBlock, occurrence: &PreparationOccurrenceTyping, scope: &Scope,
    special: &HashMap<String, ProofLogicalBinding>, base: u32,
) -> ProofTypedNode {
    let mut local = scope.clone();
    let expressions = block.items.iter().map(|item| match item {
        ScalarBlockItem::Expression(expr) => Some(form_for(expr, occurrence, &local, special, base)),
        ScalarBlockItem::LocalBinding(binding) => Some(binding_form(binding, occurrence, &mut local, special, base)),
        ScalarBlockItem::Assignment(assignment) => Some(ProofTypedNode {
            span: shifted(assignment.span, base), ty: None,
            form: assignment_form(assignment, occurrence, &local, special, base)?,
        }),
        ScalarBlockItem::LocalFunction(function) => {
            let declared = shifted(function.name_span, base);
            let formals = shifted(function.span, base);
            local.parameters.remove(&function.name);
            local.lexical_reads.insert(function.name.clone(), (declared, 0));
            Some(ProofTypedNode { span: formals, ty: None, form: ProofTypedForm::LexicalCallable {
                declaration: Some((declared, function.name.clone(), function.signature.clone(),
                    function.generic_parameters.iter().map(|parameter| parameter.name.clone()).collect())),
                formals,
                parameters: function.parameters.clone(),
                body: Box::new(callable_body(&function.body, &function.parameters, formals, occurrence, &local, special, base)),
            } })
        },
    }).collect::<Option<Vec<_>>>();
    let form = expressions.map_or(ProofTypedForm::Structured(SemanticOperation::Block), |expressions|
        ProofTypedForm::ExpressionBlock { unsafe_context: block.unsafe_context, terminated: block.terminated_items.clone(), expressions }
    );
    ProofTypedNode { span: shifted(block.span, base), ty: None, form }
}

fn callable_body(
    body: &ScalarBlock, parameters: &[String], binder: ByteSpan, occurrence: &PreparationOccurrenceTyping,
    scope: &Scope, special: &HashMap<String, ProofLogicalBinding>, base: u32,
) -> ProofTypedNode {
    let mut local = scope.clone();
    for (position, parameter) in parameters.iter().enumerate() {
        local.parameters.remove(parameter);
        local.lexical_reads.insert(parameter.clone(), (binder, position));
    }
    block_form(body, occurrence, &local, special, base)
}

fn form_for(
    expression: &ScalarExpression,
    occurrence: &PreparationOccurrenceTyping,
    scope: &Scope,
    special: &HashMap<String, ProofLogicalBinding>,
    base: u32,
) -> ProofTypedNode {
    let ty = occurrence.expression_type(expression);
    let span = shifted(span_of(expression), base);
    let form = if let Some(constant) = SemanticConstant::from_expression(expression) {
        ProofTypedForm::Constant(constant)
    } else {
        match expression {
            ScalarExpression::Name { name, .. } => {
                special.get(name).map(|term| ProofTypedForm::Logical(term.clone()))
                    .unwrap_or_else(|| scoped_read(scope, name))
            }
            ScalarExpression::IndexedRead { place, .. } | ScalarExpression::Dereference { place, .. } => projected_place(place, occurrence, scope, special, base)
                .map(|node| node.form).unwrap_or_else(|| ProofTypedForm::Structured(SemanticOperation::expression(expression))),
            ScalarExpression::Match { scrutinee, arms, .. } => ProofTypedForm::MatchShape {
                scrutinee: Box::new(form_for(scrutinee, occurrence, scope, special, base)),
                arms: arms.iter().map(|arm| {
                    let binder = shifted(arm.variant_span, base);
                    let mut local = scope.clone();
                    for (position, (name, _)) in arm.bindings.iter().enumerate() {
                        local.parameters.remove(name);
                        local.lexical_reads.insert(name.clone(), (binder, position));
                    }
                    ProofTypedNode { span: binder, ty: None, form: ProofTypedForm::MatchArmShape {
                        binder, variant: arm.variant.clone(), tag: arm.tag,
                        names: arm.bindings.iter().map(|(name, _)| name.clone()).collect(),
                        body: Box::new(block_form(&arm.body, occurrence, &local, special, base)),
                    } }
                }).collect(),
            },
            ScalarExpression::Member { receiver, name, enum_tag, .. } => ProofTypedForm::ReadMember {
                receiver: receiver.clone(), name: name.clone(), enum_tag: *enum_tag,
            },
            ScalarExpression::If { condition, then_branch, else_branch, .. } => ProofTypedForm::Apply {
                operation: SemanticOperation::expression(expression),
                operands: vec![form_for(condition, occurrence, scope, special, base),
                    block_form(then_branch, occurrence, scope, special, base),
                    block_form(else_branch, occurrence, scope, special, base)],
            },
            ScalarExpression::UnitIf { condition, then_branch, .. } => ProofTypedForm::Apply {
                operation: SemanticOperation::expression(expression),
                operands: vec![form_for(condition, occurrence, scope, special, base),
                    block_form(then_branch, occurrence, scope, special, base)],
            },
            ScalarExpression::Block(block) => block_form(block, occurrence, scope, special, base).form,
            ScalarExpression::CallableLiteral(literal) => ProofTypedForm::LexicalCallable {
                declaration: None,
                formals: span,
                parameters: literal.parameters.clone(),
                body: Box::new(callable_body(&literal.body, &literal.parameters, span, occurrence, scope, special, base)),
            },
            ScalarExpression::RawAddress { place, .. } | ScalarExpression::CheckedAddress { place, .. } =>
                projected_place(place, occurrence, scope, special, base).map_or_else(
                    || ProofTypedForm::Structured(SemanticOperation::expression(expression)),
                    |place| ProofTypedForm::Apply { operation: SemanticOperation::expression(expression), operands: vec![place] },
                ),
            ScalarExpression::Assignment(assignment) => assignment_form(assignment, occurrence, scope, special, base)
                .unwrap_or_else(|| ProofTypedForm::Structured(SemanticOperation::expression(expression))),
            ScalarExpression::StructLiteral { fields, .. } => ProofTypedForm::StructFields {
                names: fields.iter().map(|field| (field.name.clone(), field.allocator.is_some())).collect(),
                operands: fields.iter().flat_map(|field| field.allocator.iter().chain(std::iter::once(&field.value)))
                    .map(|child| form_for(child, occurrence, scope, special, base)).collect(),
            },
            ScalarExpression::GeneratedArray { factory, count, .. } => ProofTypedForm::Apply {
                operation: SemanticOperation::expression(expression),
                operands: vec![form_for(factory, occurrence, scope, special, base),
                    form_for(count, occurrence, scope, special, base)],
            },
            ScalarExpression::Unary { operand, .. } => ProofTypedForm::Apply {
                operation: SemanticOperation::expression(expression),
                operands: vec![form_for(operand, occurrence, scope, special, base)],
            },
            ScalarExpression::Binary { left, right, .. } => ProofTypedForm::Apply {
                operation: SemanticOperation::expression(expression),
                operands: [left, right].into_iter().map(|child| form_for(child, occurrence, scope, special, base)).collect(),
            },
            ScalarExpression::Call { receiver: Some(receiver), name, type_arguments, arguments, .. } if receiver == "core" => {
                if let Some(operation) = CoreOperationId::from_name(name) {
                    ProofTypedForm::Core {
                        operation,
                        type_arguments: type_arguments.iter().map(|argument| argument.ty.clone()).collect(),
                        operands: arguments.iter().map(|child| form_for(child, occurrence, scope, special, base)).collect(),
                    }
                } else {
                    ProofTypedForm::Structured(SemanticOperation::expression(expression))
                }
            }
            ScalarExpression::Call { receiver, name, type_arguments, arguments, overload_selection, .. } => {
                let checked = occurrence.call_signature(expression);
                let resolved = match receiver {
                    Some(receiver) => scope.parameters.get(receiver).cloned(),
                    None => scope.parameters.get(name).cloned(),
                };
                ProofTypedForm::Invoke {
                    callee: ProofInvocationShape {
                        name: name.clone(), receiver: receiver.clone(), binding: resolved,
                        lexical_binding: scope.lexical_reads.get(receiver.as_ref().unwrap_or(name)).copied(),
                        type_arguments: type_arguments.iter().map(|argument| argument.ty.clone()).collect(),
                        overload: checked.and_then(|call| call.overload.clone()).or_else(|| overload_selection.clone()),
                        overload_origin: checked.and_then(|call| call.overload_origin),
                    },
                    operands: arguments.iter().map(|child| form_for(child, occurrence, scope, special, base)).collect(),
                }
            }
            ScalarExpression::IndexedCall { place, arguments, .. } => {
                if let Some(place) = projected_place(place, occurrence, scope, special, base) {
                    ProofTypedForm::IndexedInvoke {
                        place: Box::new(place),
                        operands: arguments.iter().map(|child| form_for(child, occurrence, scope, special, base)).collect(),
                    }
                } else {
                    ProofTypedForm::Structured(SemanticOperation::expression(expression))
                }
            }
            ScalarExpression::ValueField { receiver, indices, name, .. } => ProofTypedForm::ValueField {
                receiver: Box::new(form_for(receiver, occurrence, scope, special, base)), name: name.clone(),
                indices: indices.iter().map(|child| form_for(child, occurrence, scope, special, base)).collect(),
            },
            ScalarExpression::EnumConstructor { enumeration, variant, arguments, .. } => ProofTypedForm::EnumConstruct {
                enumeration: enumeration.clone(), variant: variant.clone(),
                operands: arguments.iter().map(|child| form_for(child, occurrence, scope, special, base)).collect(),
            },
            ScalarExpression::ArrayLiteral { elements, .. } => ProofTypedForm::Apply {
                operation: SemanticOperation::expression(expression),
                operands: elements.iter().map(|child| form_for(child, occurrence, scope, special, base)).collect(),
            },
            _ => ProofTypedForm::Structured(SemanticOperation::expression(expression)),
        }
    };
    ProofTypedNode { span, ty, form }
}

fn region_seed(
    scope: &Scope, span: ByteSpan, body: ScalarBlock, occurrence: PreparationOccurrenceTyping,
    assignments: super::super::inference::ScalarAssignmentTyping,
) -> ProofRegionSeed {
    let names: Vec<_> = scope.parameters.keys().cloned().collect();
    let signature = ScalarType::Callable {
        parameters: names.iter().map(|name| scope.types[name].clone()).collect(),
        outputs: ScalarOutputSequence {
            outputs: body.final_output_values.iter().map(|result| ScalarOutput {
                ty: result.ty.clone(), span: result.span,
            }).collect(),
            span: body.span,
        },
    };
    // These are internal formal slots, never source provenance.
    let name_spans: Vec<_> = (0..names.len()).map(|index| {
        let key = u32::MAX - u32::try_from(index).expect("source offsets fit in u32");
        ByteSpan::new(key, key)
    }).collect();
    ProofRegionSeed {
        enclosing_proof: scope.enclosing_proof,
        parameters: scope.parameters.values().cloned().collect(), names,
        name_spans, signature, span, body, occurrence, assignments,
    }
}

struct DeferredExists {
    marker: String,
    node: CstNode,
}

struct Checker<'p> {
    module: usize,
    modules: &'p [ScalarModuleTyping<'p>],
    declarations: &'p ScalarDeclarationEnvironment,
    overloads: ScalarTypingView<'p>,
    proof_signatures: &'p ProofNamespace,
    generic_parameters: &'p [ScalarGenericParameter],
    type_arguments: Option<&'p BTreeMap<String, ScalarType>>,
    regions: Vec<Option<ProofRegionSeed>>,
    owners: ScalarAssignmentOwners,
    diagnostics: Vec<Diagnostic>,
    terms: Vec<PreparedProofTermType>,
    uses: Vec<PreparedProofUse>,
}

pub(super) fn check(
    project: &ScalarProject,
    proofs: &[ProofDeclaration],
    bindings: &mut [Vec<(TypedProofForBinding, Option<ProofTypeArguments>)>],
    declarations: &ScalarDeclarationEnvironment,
    overloads: &ScalarOverloadEnvironment,
) -> (Vec<Diagnostic>, ProofRegionSeeds) {
    if proofs.is_empty() { return (Vec::new(), Vec::new()); }
    let modules = modules(project);
    let proof_signatures = namespace(project, proofs, |ordinal, signature| {
        signature.extend(bindings[ordinal].iter().map(|(plan, _)| plan.inputs.clone()));
    });
    let mut diagnostics = Vec::new();
    let mut regions = Vec::new();
    for (proof, family) in proofs.iter().zip(bindings) {
        let mut family_regions = Vec::new();
        for (binding, arguments) in family {
            let (mut errors, seeds) = check_one(project, &modules, proof, binding,
                declarations, overloads, &proof_signatures, &[], arguments.as_deref());
            diagnostics.append(&mut errors);
            family_regions.push(seeds);
        }
        regions.push(family_regions);
    }
    (diagnostics, regions)
}

pub(super) fn check_instance(
    prepared: &super::super::PreparedScalarProject, ordinal: usize, binding: &mut TypedProofForBinding,
    declarations: &ScalarDeclarationEnvironment, overloads: &ScalarOverloadEnvironment,
    proof_signatures: &ProofNamespace, generic_parameters: &[ScalarGenericParameter],
    type_arguments: Option<&BTreeMap<String, ScalarType>>,
) -> (Vec<Diagnostic>, Vec<Option<ProofRegionSeed>>) {
    let project = prepared.project();
    let proofs = prepared.proof_declarations();
    check_one(project, &modules(project), &proofs[ordinal], binding,
        declarations, overloads, proof_signatures, generic_parameters, type_arguments)
}

pub(super) fn prepared_namespace(prepared: &super::super::PreparedScalarProject) -> ProofNamespace {
    namespace(prepared.project(), prepared.proof_declarations(), |index, signature| {
        signature.extend(prepared.proof_plans(index).iter().map(|plan| plan.inputs.clone()));
    })
}

fn modules(project: &ScalarProject) -> Vec<ScalarModuleTyping<'_>> {
    project.modules.iter().map(|module| ScalarModuleTyping {
        source: &module.source,
        members: &module.members,
        inferred_storage: &module.inferred_storage,
        namespace_bindings: &module.namespace_bindings,
        structs: &module.structs,
        enums: &module.enums,
        target_layout: module.target_layout,
    }).collect()
}

fn namespace(
    project: &ScalarProject, proofs: &[ProofDeclaration], mut collect: impl FnMut(usize, &mut Vec<Vec<ScalarType>>),
) -> ProofNamespace {
    let owners: HashMap<_, _> = project.modules.iter().map(|module| (&module.source, module)).collect();
    proofs.iter().enumerate().map(|(ordinal, proof)| {
        let mut prepared = Vec::new();
        collect(ordinal, &mut prepared);
        let target = owners.get(&proof.source).and_then(|owner| super::signature(project, owner, &proof.target));
        let family = target.as_ref().filter(|(_, external, _)| external.is_none())
            .and_then(|(source, _, _)| owners.get(*source))
            .and_then(|owner| owner.items.iter().find_map(|item| match item {
                ScalarItem::Function(function) if function.name == proof.target.member => Some(function),
                _ => None,
            }));
        let mut generic = Vec::new();
        if let Some(family) = family {
            let arms = if family.overload_arms.is_empty() { std::slice::from_ref(family) } else { &family.overload_arms };
            for arm in arms {
                if arm.generic_parameters.is_empty() { continue; }
                if let ScalarType::Callable { parameters, outputs } = &arm.signature {
                    if parameters.len() == proof.inputs.len() && super::proof_output_types(outputs).len() == proof.outputs.len() {
                        generic.push((arm.generic_parameters.clone(), parameters.clone()));
                    }
                }
            }
        }
        let declared_overload = family.filter(|function| !function.overload_arms.is_empty())
            .and_then(|function| target.as_ref().map(|(source, _, _)| ((*source).clone(), function.name.clone())));
        ((proof.source.clone(), proof.name.clone()), LogicalProofAbi {
            declaration: ordinal, arity: proof.inputs.len(), output_arity: proof.outputs.len(), prepared, generic, declared_overload,
        })
    }).collect()
}

fn check_one(
    project: &ScalarProject, modules: &[ScalarModuleTyping<'_>], proof: &ProofDeclaration,
    binding: &mut TypedProofForBinding, declarations: &ScalarDeclarationEnvironment,
    overloads: &ScalarOverloadEnvironment, proof_signatures: &ProofNamespace,
    generic_parameters: &[ScalarGenericParameter], type_arguments: Option<&BTreeMap<String, ScalarType>>,
) -> (Vec<Diagnostic>, Vec<Option<ProofRegionSeed>>) {
    let (module, owner) = project.modules.iter().enumerate().find(|(_, module)| module.source == proof.source)
        .expect("proof declaration was registered against the prepared module");
    let mut check = Checker {
        module,
        modules,
        declarations,
        overloads: overloads.typing(module),
        proof_signatures,
        generic_parameters,
        type_arguments,
        regions: Vec::new(),
        owners: ScalarAssignmentOwners::new(&[]),
        diagnostics: Vec::new(),
        terms: Vec::new(),
        uses: Vec::new(),
    };
    let mut entry = module_scope(owner);
    entry.extend(&proof.inputs, &binding.inputs, PreparedProofInput::CallInput);
    let mut exit = entry.clone();
    exit.extend(&proof.outputs, &binding.outputs, PreparedProofInput::CallOutput);
    let applicability = proof.where_condition.as_ref().map(|condition| {
        check.expression(condition, &entry, &entry, Some(&ScalarType::Bool));
        check.last_term()
    });
    let decreases = proof.decreases.iter().map(|measure| {
        let ty = check.expression(measure, &entry, &entry, None);
        if !is_integer_type(&ty) && !matches!(ty, ScalarType::F32 | ScalarType::F64 | ScalarType::Error) {
            check.reject(measure.span(), "proof decrease measure must be numeric");
        }
        check.last_term()
    }).collect();
    let universal_domains = proof.quantified.iter().enumerate().map(|(index, variable)| {
        let ty = check.binding_type(&variable.syntax_type.syntax(), variable.syntax_type.span().start);
        entry.insert(variable.name.clone(), ty.clone(), PreparedProofInput::Universal(index));
        exit.insert(variable.name.clone(), ty.clone(), PreparedProofInput::Universal(index));
        binding.quantified.push(ty);
        variable.where_condition.as_ref().map(|condition| {
            check.expression(condition, &exit, &entry, Some(&ScalarType::Bool));
            check.last_term()
        })
    }).collect();
    check.expression(&proof.conclusion, &exit, &entry, Some(&ScalarType::Bool));
    let conclusion = check.last_term();
    let witness_goal = check.terms.get(conclusion).map(|term| term.graph.clone());
    let steps = check.steps(&proof.steps, &exit, &entry, witness_goal.as_ref());
    binding.plan = Some(PreparedProofPlan {
        applicability, universal_domains, conclusion, decreases, steps,
    });
    binding.terms = check.terms;
    binding.uses = check.uses;
    (check.diagnostics, check.regions)
}

fn module_scope(module: &ScalarModule) -> Scope {
    let mut scope = module.members.clone();
    scope.extend(module.inferred_storage.iter().map(|(name, (_, ty))| (name.clone(), ty.clone())));
    for item in &module.items {
        match item {
            ScalarItem::Function(function) => {
                scope.insert(function.name.clone(), function.signature.clone());
            }
            ScalarItem::Binding(binding) => scope.extend(binding.receivers.iter()
                .map(|receiver| (receiver.name.clone(), receiver.ty.clone()))),
            _ => {}
        }
    }
    Scope { types: scope, ..Scope::default() }
}

fn shifted(span: ByteSpan, base: u32) -> ByteSpan {
    ByteSpan::new(span.start + base, span.end + base)
}

fn shift_diagnostics(diagnostics: &mut [Diagnostic], source: &SourceIdentity, by: u32) {
    for diagnostic in diagnostics {
        for label in &mut diagnostic.labels {
            if &label.span.source == source {
                label.span.range = shifted(label.span.range, by);
            }
        }
    }
}

impl Checker<'_> {
    fn last_term(&self) -> usize {
        self.terms.len() - 1
    }

    fn reject(&mut self, span: ByteSpan, message: &str) {
        self.diagnostics.push(diagnostic(self.modules[self.module].source, span, message.into()));
    }

    fn binding_type(&mut self, node: &CstNode, base: u32) -> ScalarType {
        let ty = derive_type(node);
        let ty = if let Some(arguments) = self.type_arguments {
            super::super::substitute_type(&ty, arguments)
        } else { ty };
        let ty = resolve_scoped_type_in_project(&ty, self.declarations, self.module, self.generic_parameters);
        let start = self.diagnostics.len();
        let module = &self.modules[self.module];
        validate_module_generic_type(module, &ty, byte_span(node), self.generic_parameters, &mut self.diagnostics);
        shift_diagnostics(&mut self.diagnostics[start..], module.source, base);
        ty
    }

    fn expression(
        &mut self, term: &ProofFormattedNode, scope: &Scope, entry: &Scope, expected: Option<&ScalarType>,
    ) -> ScalarType {
        self.expression_cursor(&term.syntax(), term.span().start, scope, entry, expected)
    }

    fn expression_cursor(
        &mut self, cursor: &CstNode, base: u32, scope: &Scope, entry: &Scope, expected: Option<&ScalarType>,
    ) -> ScalarType {
        self.infer_expression(cursor, base, scope, entry, expected, false).0
    }

    fn infer_expression(
        &mut self, cursor: &CstNode, base: u32, scope: &Scope, entry: &Scope, expected: Option<&ScalarType>,
        rewrite_equality: bool,
    ) -> (ScalarType, Option<ScalarType>) {
        let mut scope = scope.clone();
        let mut green = GreenNodeBuilder::new();
        let mut special = HashMap::new();
        let mut deferred_exists = Vec::new();
        self.project_for_typing(cursor, base, &mut scope, entry, &mut green, &mut special, &mut deferred_exists, false);
        let projected = CstNode::new_root(green.finish());
        let mut expression = derive_expression(&projected);
        resolve_expression_types_project(&mut expression, self.declarations, self.module,
            self.generic_parameters, self.type_arguments);
        let raw_span = byte_span(&projected);
        let module = &self.modules[self.module];
        // Preserve the same semantic tag, payload-place and field facts
        // the ordinary frontend resolves before freezing occurrences.
        let mut projected_item = ScalarItem::Executable(ScalarBlockItem::Expression(expression));
        resolve_module_item_places(
            &mut projected_item, module, self.modules, &module_nominal_types(module), &scope.types,
            self.declarations, self.module, &self.overloads, &self.owners,
        );
        let ScalarItem::Executable(projected_item) = projected_item else { unreachable!() };
        let mut body = ScalarBlock {
            items: vec![projected_item],
            terminated_items: vec![false],
            final_output_values: Vec::new(), span: raw_span, unsafe_context: false,
        };
        let ScalarBlockItem::Expression(expression) = &body.items[0] else { unreachable!() };
        let mut local_diagnostics = Vec::new();
        let mut inferred = ScalarInferenceBuilder::for_validation(&self.owners);
        scope.request_lexical_scopes(&mut inferred);
        let names: BTreeSet<_> = scope.types.keys().cloned().collect();
        let folded: BTreeMap<_, _> = scope.types.keys()
            .map(|key| (key.to_ascii_lowercase(), (key.clone(), ByteSpan::new(0, 0))))
            .collect();
        let ty = expression_type_in_module_expected(
            expression, expected, &scope.types, &names, &folded, module,
            self.modules, &mut local_diagnostics, false, &self.overloads, &mut inferred,
        );
        if let Some(expected) = expected {
            expect_module_type(module, expected, &ty, byte_span(&projected), &mut local_diagnostics);
        }
        let can_prepare = local_diagnostics.is_empty() && ty != ScalarType::Error;
        shift_diagnostics(&mut local_diagnostics, module.source, base + byte_span(cursor).start);
        self.diagnostics.extend(local_diagnostics);
        let (assignments, checked) = inferred.finish();
        if can_prepare {
            for deferred in deferred_exists {
                let live = checked.proof_lexical_scope(&deferred.marker)
                    .expect("an ordinary typed proof demand has a lexical receipt");
                let logical = self.finish_exists(&deferred.node, base, &scope, entry, Some(live));
                scope.insert(deferred.marker.clone(), ScalarType::Bool, PreparedProofInput::Logical(logical.clone()));
                special.insert(deferred.marker, logical);
            }
        }
        let mut graph = form_for(expression, &checked, &scope, &special, base + byte_span(cursor).start);
        graph.ty = Some(ty.clone());
        let operand = match &graph.form {
            ProofTypedForm::Apply { operation: SemanticOperation::Binary(BinaryOperator::Equal), operands } => {
                operands.iter().find_map(|child| child.ty.clone())
            }
            _ => None,
        };
        let span = shifted(byte_span(cursor), base);
        let evaluation = if rewrite_equality { PreparedProofTermEvaluation::RewriteEqualityOperands }
            else { PreparedProofTermEvaluation::Value };
        let region = if can_prepare {
            // Keep the authored operation and its original AST allocation.
            // Rewrite can request observations at its exact checked occurrence;
            // do not lower its operands as two independent outputs.
            body.final_output_values.push(ScalarOutputValue { position: 0, ty: ty.clone(), span: raw_span, value: expression.clone() });
            Some(region_seed(&scope, span, body, checked, assignments))
        } else { None };
        self.regions.push(region);
        self.terms.push(PreparedProofTermType {
            span, ty: ty.clone(), evaluation, graph,
        });
        (ty, operand)
    }

    fn project_for_typing(
        &mut self, node: &CstNode, base: u32, scope: &mut Scope, entry: &Scope,
        builder: &mut GreenNodeBuilder<'_>, special: &mut HashMap<String, ProofLogicalBinding>,
        deferred_exists: &mut Vec<DeferredExists>, has_inner_lexical_scope: bool,
    ) {
        // These private type-only names are impossible in authored Wosy.
        // Keeping length preserves offsets of ordinary neighboring terms.
        let marker = |scope: &Scope| {
            let bytes: u32 = node.text_range().len().into();
            (special.len() + deferred_exists.len()..).map(|id|
                format!("\0{id:0width$}", width = (bytes as usize).saturating_sub(1))
            ).find(|name| !scope.types.contains_key(name)).expect("fresh proof marker")
        };
        if node.kind() == SyntaxKind::ProofExists && (has_inner_lexical_scope || scope.enclosing_proof.is_some()) {
            let name = marker(scope);
            let binder = names(node).next().expect("existential binding");
            let wanted = node.descendants_with_tokens().filter_map(NodeOrToken::into_token)
                .filter(|token| token.kind() == SyntaxKind::Identifier && token.text() != binder)
                .map(|token| token.text().to_owned()).collect::<BTreeSet<_>>();
            scope.lexical_requests.insert(name.clone(), wanted);
            scope.types.insert(name.clone(), ScalarType::Bool);
            deferred_exists.push(DeferredExists { marker: name.clone(), node: node.clone() });
            builder.token(WosyLanguage::kind_to_raw(SyntaxKind::Identifier), &name);
            return;
        }
        let logical = if node.kind() == SyntaxKind::ProofExists {
            Some((ScalarType::Bool, self.finish_exists(node, base, scope, entry, None)))
        } else { self.special_type(node, base, entry) };
        if let Some((ty, logical)) = logical {
            let name = marker(scope);
            special.insert(name.clone(), logical.clone());
            scope.insert(name.clone(), ty, PreparedProofInput::Logical(logical));
            builder.token(WosyLanguage::kind_to_raw(SyntaxKind::Identifier), &name);
            return;
        }
        let has_inner_lexical_scope = has_inner_lexical_scope
            || matches!(node.kind(), SyntaxKind::Block | SyntaxKind::MatchArm | SyntaxKind::CallableLiteral);
        builder.start_node(WosyLanguage::kind_to_raw(node.kind()));
        for element in node.children_with_tokens() {
            match element {
                NodeOrToken::Node(child) => self.project_for_typing(
                    &child, base, scope, entry, builder, special, deferred_exists, has_inner_lexical_scope,
                ),
                NodeOrToken::Token(token) => builder.token(WosyLanguage::kind_to_raw(token.kind()), token.text()),
            }
        }
        builder.finish_node();
    }

    fn finish_exists(
        &mut self, node: &CstNode, base: u32, scope: &Scope, entry: &Scope,
        live: Option<&BTreeMap<String, ScalarType>>,
    ) -> ProofLogicalBinding {
        let name = names(node).next().expect("existential binding");
        let ty = self.binding_type(&child(node, SyntaxKind::TypeSpec), base);
        let mut local = scope.clone();
        let mut local_entry = entry.clone();
        let binder = shifted(byte_span(node), base);
        if let Some(live) = live {
            local.enclosing_proof = Some(binder);
            // Only the ordinary prepared capture inventory may assign
            // a lexical slot. The original proof formals do not shadow
            // an ordinary local of the same authored name.
            for (position, (name, typed)) in live.iter().enumerate() {
                local.types.insert(name.clone(), typed.clone());
                local.parameters.remove(name);
                local.lexical_reads.insert(name.clone(), (binder, position));
            }
        }
        let selected = PreparedProofInput::Existential(binder);
        local.insert(name.clone(), ty.clone(), selected.clone());
        // Actual lexical state must never become part of core.old.
        local_entry.insert(name.clone(), ty.clone(), selected);
        let mut expressions: Vec<_> = node.children().filter(|child| child.kind() == SyntaxKind::Expression)
            .map(|expression| {
                self.expression_cursor(&expression, base, &local, &local_entry, Some(&ScalarType::Bool));
                self.terms.len() - 1
            }).collect();
        let predicate = expressions.pop().expect("existential predicate");
        ProofLogicalBinding::Existential { name, binder, ty, domain: expressions.pop(), predicate }
    }

    fn special_type(
        &mut self, node: &CstNode, base: u32, entry: &Scope,
    ) -> Option<(ScalarType, ProofLogicalBinding)> {
        if node.kind() == SyntaxKind::Call {
            let callee = child(node, SyntaxKind::QualifiedCall);
            if names(&callee).eq(["core", "old"]) {
                let span = shifted(byte_span(node), base);
                let arguments: Vec<_> = node.children().filter(|child| child.kind() == SyntaxKind::Expression).collect();
                let generic = node.children().any(|child| child.kind() == SyntaxKind::GenericTypeArguments);
                if let ([argument], false) = (&arguments[..], generic) {
                    let ty = self.expression_cursor(argument, base, entry, entry, None);
                    return Some((ty, ProofLogicalBinding::Entry { expression: self.terms.len() - 1 }));
                }
                self.reject(span, "core.old expects exactly one entry-state expression");
                // This declaration is rejected; no graph will be published.
                return Some((ScalarType::Error, ProofLogicalBinding::Entry { expression: self.terms.len() }));
            }
        }
        None
    }

    fn proof_use(&mut self, invocation: &ProofFormattedNode, scope: &Scope, entry: &Scope) -> Option<usize> {
        let root = invocation.syntax();
        let call = root.descendants().find(|node| node.kind() == SyntaxKind::Call)
            .expect("core.use retains a named proof call");
        let callee = child(&call, SyntaxKind::QualifiedCall);
        let path: Vec<_> = names(&callee).collect();
        let current = &self.modules[self.module];
        let found = match path.as_slice() {
            [name] => Some((current.source.clone(), name.clone())),
            [namespace, name] if !super::super::is_module_private_name(name) => {
                current.namespace_bindings.iter().find(|binding| &binding.binding == namespace)
                    .map(|binding| (binding.target.clone(), name.clone()))
            }
            _ => None,
        };
        let Some((source, proof_name)) = found else {
            self.reject(invocation.span(), "cannot resolve proof name in core.use");
            return None;
        };
        let Some(abi) = self.proof_signatures.get(&(source.clone(), proof_name.clone())) else {
            self.reject(invocation.span(), "core.use needs a declared proof");
            return None;
        };
        let args: Vec<_> = call.children().filter(|node| node.kind() == SyntaxKind::Expression).collect();
        let generic = call.children().any(|node| node.kind() == SyntaxKind::GenericTypeArguments);
        if args.len() != abi.arity || generic {
            self.reject(invocation.span(), "core.use arguments must match the proof's input positions");
            return None;
        }
        let declaration_ordinal = abi.declaration;
        // An authored citation has no expected callee result. Agreeing
        // parameter positions can guide ordinary typing; remaining positions
        // are inferred without borrowing a type from whichever arm came first.
        let exact = |left: &ScalarType, right: &ScalarType|
            super::super::scalar_type_equal_with_array_widening(left, right, false);
        let expected: Vec<_> = (0..abi.arity).map(|position| {
            // A generic family can still have an invariant positional
            // type, such as the U8 measure in fn<T>(T, U8, Bool). Consult
            // every declaration, not whichever specialization happened
            // to run. The ordinary ABI matcher identifies type binders.
            let mut candidates = abi.prepared.iter().map(|inputs| inputs.get(position))
                .chain(abi.generic.iter().map(|(binders, inputs)| {
                    let input = inputs.get(position)?;
                    let mut used = BTreeMap::new();
                    (super::super::infer_overload_substitutions(input, input, binders, &mut used)
                        && used.is_empty()).then_some(input)
                }));
            let first = candidates.next()??;
            candidates.all(|candidate| candidate.is_some_and(|ty| exact(ty, first)))
                .then(|| first.clone())
        }).collect();
        // If overload arms disagree on a literal width, type the other
        // arguments once and let the ordinary overload matcher choose the
        // full signature. The term ordinals still bind in source order.
        let overloads = self.overloads;
        let overload = abi.declared_overload.as_ref().and_then(|(source, member)| overloads.first(source, member));
        let mut arguments = vec![None; abi.arity];
        let mut argument_types = vec![None; abi.arity];
        let diagnostics_before = self.diagnostics.len();
        for (position, (arg, expected)) in args.iter().zip(&expected).enumerate() {
            if expected.is_none() && overload.is_some()
                && matches!(overload_argument_from_actual(&derive_expression(arg), &ScalarType::Error),
                    ScalarOverloadArgument::IntegerLiteral)
            { continue; }
            argument_types[position] = Some(self.expression_cursor(
                arg, invocation.span().start, scope, entry, expected.as_ref()));
            arguments[position] = Some(self.last_term());
        }
        if argument_types.iter().any(Option::is_none) {
            if self.diagnostics.len() != diagnostics_before { return None; }
            let overload = overload.expect("deferred literal belongs to an overload");
            let candidates = argument_types.iter().map(|ty| ty.as_ref().map_or(
                ScalarOverloadArgument::IntegerLiteral, |ty| ScalarOverloadArgument::Typed(ty.clone())))
                .collect::<Vec<_>>();
            let Ok((ScalarType::Callable { parameters, .. }, _)) =
                resolve_overload_candidates(overload.arms.iter().enumerate().filter(|(_, arm)| {
                    matches!(&arm.signature, ScalarType::Callable { parameters, outputs }
                        if parameters.len() == abi.arity && super::proof_output_types(outputs).len()
                            == abi.output_arity)
                }), &candidates, &[], OverloadReceivers::RequiredPrefix)
            else {
                self.reject(invocation.span(), "core.use arguments do not match a unique prepared proof signature");
                return None;
            };
            for (position, expected) in parameters.iter().enumerate() {
                if argument_types[position].is_some() { continue; }
                argument_types[position] = Some(self.expression_cursor(
                    &args[position], invocation.span().start, scope, entry, Some(expected)));
                arguments[position] = Some(self.last_term());
            }
        }
        let arguments = arguments.into_iter().collect::<Option<Vec<_>>>()?;
        let argument_types = argument_types.into_iter().collect::<Option<Vec<_>>>()?;
        // One whole ABI must match, not independent positions from different
        // signatures. Preserve the declaration's family when no instance is
        // known; the runtime must still obtain an exact verified activation.
        let succeeds = abi.prepared.iter().any(|inputs|
            inputs.iter().zip(&argument_types).all(|(input, actual)| exact(input, actual)))
            || abi.generic.iter().any(|(binders, inputs)| {
                let mut substitutions = BTreeMap::new();
                inputs.iter().zip(&argument_types).all(|(pattern, actual)|
                    super::super::infer_overload_substitutions(pattern, actual, binders, &mut substitutions))
            });
        if self.diagnostics.len() == diagnostics_before && !succeeds
            && (!abi.prepared.is_empty() || !abi.generic.is_empty())
        {
            self.reject(invocation.span(), "core.use arguments do not match any prepared proof signature");
            return None;
        }
        let ordinal = self.uses.len();
        self.uses.push(PreparedProofUse {
            span: invocation.span(), declaration_source: source, proof_name, declaration_ordinal, arguments,
        });
        Some(ordinal)
    }

    fn steps(
        &mut self, body: &[ProofSyntaxStep], scope: &Scope, entry: &Scope, witness_goal: Option<&ProofTypedNode>,
    ) -> Vec<PreparedProofStep> {
        let mut rewritten_goal = None;
        let mut normalized = Vec::new();
        for step in body {
            let witness_goal = rewritten_goal.as_ref().or(witness_goal);
            let rule = match &step.operation {
                ProofSyntaxOperation::Show(proposition) => {
                    self.expression(proposition, scope, entry, Some(&ScalarType::Bool));
                    PreparedProofRule::Show(self.last_term())
                }
                ProofSyntaxOperation::Witness(value) => {
                    let candidates = witness_goal.and_then(ProofTypedNode::witness_binders);
                    let witness_type = candidates.as_ref().and_then(|candidates| {
                        let (_, first) = candidates.first()?;
                        candidates.iter().all(|(_, ty)| super::super::scalar_type_equal_with_array_widening(first, ty, false))
                            .then_some(*first)
                    });
                    self.expression(value, scope, entry, witness_type);
                    PreparedProofRule::Witness(self.last_term())
                }
                ProofSyntaxOperation::Rewrite { equality, context, .. } => {
                    let (ty, operand) = self.infer_expression(
                        &equality.syntax(), equality.span().start, scope, entry, Some(&ScalarType::Bool), true,
                    );
                    let equation = self.last_term();
                    let Some(hole_type) = operand else {
                        if ty != ScalarType::Error {
                            self.reject(equality.span(), "core.rewrite requires an equality of typed terms");
                        }
                        continue;
                    };
                    let mut local = scope.clone();
                    local.insert("_".into(), hole_type, PreparedProofInput::RewriteHole);
                    self.expression(context, &local, entry, Some(&ScalarType::Bool));
                    let context = self.last_term();
                    // Structural selection only provides a possible type
                    // context. The equality and its use are checked later.
                    if let Some(goal) = witness_goal {
                        if let (Some(equality_term), Some(context_term)) =
                            (self.terms.get(equation), self.terms.get(context))
                        {
                            if let Ok((selected, _)) = super::rewrite::select_prepared_rewrite(
                                goal, &equality_term.graph, &context_term.graph, &self.terms,
                            ) {
                                rewritten_goal = Some(selected);
                            }
                        }
                    }
                    PreparedProofRule::Rewrite { equality: equation, context }
                }
                ProofSyntaxOperation::If { condition, then_steps, else_steps } => {
                    self.expression(condition, scope, entry, Some(&ScalarType::Bool));
                    let condition = self.last_term();
                    let matching_goal = witness_goal.and_then(|goal| {
                        let ProofTypedForm::Apply { operation: SemanticOperation::SelectValue, operands } =
                            &goal.transparent_goal().form else { return None; };
                        let [selector, yes, no] = operands.as_slice() else { return None; };
                        super::rewrite::same_shape(selector, &self.terms.get(condition)?.graph, &self.terms)
                            .then_some((yes, no))
                    });
                    let (then_goal, else_goal) = matching_goal.map_or((witness_goal, witness_goal),
                        |(yes, no)| (Some(yes), Some(no)));
                    PreparedProofRule::If {
                        condition,
                        then_steps: self.steps(then_steps, scope, entry, then_goal),
                        else_steps: self.steps(else_steps, scope, entry, else_goal),
                    }
                }
                ProofSyntaxOperation::Match { scrutinee, arms } => {
                    let actual = self.expression(scrutinee, scope, entry, None);
                    let scrutinee_index = self.last_term();
                    let Some((id, access)) = match_enum_access(&actual) else {
                        if actual != ScalarType::Error {
                            self.reject(scrutinee.span(), "a proof match scrutinee must be an enum or checked reference to an enum");
                        }
                        continue;
                    };
                    let variants = self.modules.iter().find_map(|module| {
                        module.enums.iter().find(|decl| &decl.id == id).map(|decl| decl.variants.clone())
                    }).unwrap_or_default();
                    let selected_goals = witness_goal.and_then(|goal| {
                        let ProofTypedForm::MatchShape { scrutinee, arms } =
                            &goal.transparent_goal().form else { return None; };
                        super::rewrite::same_shape(scrutinee, &self.terms.get(scrutinee_index)?.graph, &self.terms)
                            .then_some(arms.as_slice())
                    });
                    let mut seen = BTreeSet::new();
                    let mut normalized_arms = Vec::new();
                    for arm in arms {
                        let Some(variant) = variants.iter().find(|variant| variant.name == arm.variant) else {
                            self.reject(arm.span, "unknown variant in proof match");
                            continue;
                        };
                        if !seen.insert(arm.variant.as_str()) {
                            self.reject(arm.span, "duplicate variant in proof match");
                        }
                        if variant.payload.len() != arm.parameters.len() {
                            self.reject(arm.span, "proof match bindings must match the variant's payload arity");
                            continue;
                        }
                        if arm.parameters.iter().collect::<BTreeSet<_>>().len() != arm.parameters.len() {
                            self.reject(arm.span, "duplicate payload binding in proof match");
                            continue;
                        }
                        if arm.parameters.iter().any(|name| name == "_") {
                            self.reject(arm.span, "underscore is reserved for the proof rewrite hole");
                            continue;
                        }
                        let mut local = scope.clone();
                        let payload: Vec<_> = variant.payload.iter().map(|ty| match_payload_type(ty, access)).collect();
                        local.extend(&arm.parameters, &payload, |position| PreparedProofInput::MatchPayload { arm: arm.span, position });
                        let arm_goal = selected_goals.and_then(|goals| goals.iter().find(|goal|
                            matches!(&goal.form, ProofTypedForm::MatchArmShape { tag: Some(tag), .. }
                                if *tag == variant.tag))).or(witness_goal);
                        normalized_arms.push(PreparedProofArm {
                            span: arm.span,
                            tag: variant.tag,
                            access,
                            parameters: arm.parameters.clone(),
                            steps: self.steps(&arm.steps, &local, entry, arm_goal),
                        });
                    }
                    if seen.len() != variants.len() {
                        self.reject(scrutinee.span(), "proof match must cover each variant");
                    }
                    PreparedProofRule::Match { scrutinee: scrutinee_index, arms: normalized_arms }
                }
                ProofSyntaxOperation::Use(invocation) => {
                    let Some(ordinal) = self.proof_use(invocation, scope, entry) else { continue };
                    PreparedProofRule::Use(ordinal)
                }
            };
            normalized.push(PreparedProofStep { span: step.span, rule });
        }
        normalized
    }
}

#[cfg(test)]
mod witness_shape_tests {
    use super::*;

    #[test]
    fn prepared_nonexistential_classification_does_not_guess_the_result_shape_of_a_call() {
        let typed = |form| ProofTypedNode { span: ByteSpan::new(0, 0), ty: None, form };
        let comparison = typed(ProofTypedForm::Apply {
            operation: SemanticOperation::Binary(crate::BinaryOperator::GreaterEqual),
            operands: Vec::new(),
        });
        let nonexistential = typed(ProofTypedForm::Apply {
            operation: SemanticOperation::Unary(crate::UnaryOperator::LogicalNot),
            operands: Vec::new(),
        });
        let unresolved = typed(ProofTypedForm::Structured(SemanticOperation::InvokeName));
        assert!(comparison.definitely_nonexistential_goal());
        assert!(nonexistential.definitely_nonexistential_goal());
        assert!(!unresolved.definitely_nonexistential_goal());
    }
}
