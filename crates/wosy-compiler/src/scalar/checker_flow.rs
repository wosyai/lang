use std::{borrow::Cow, collections::HashMap, rc::Rc};
#[cfg(feature = "internal-checker")]
pub(super) mod ordinary_scalar_arithmetic;
#[cfg(feature = "internal-checker")]
pub(super) mod difference_bounds;
#[cfg(feature = "internal-checker")]
mod additive_rows;
#[cfg(feature = "internal-checker")]
mod signed_order;
#[cfg(feature = "internal-checker")]
mod relational_rows;
#[cfg(feature = "internal-checker")]
use std::collections::HashSet;

use num_bigint::BigInt;

use super::{
    checker_directive::CheckerOperation,
    control::{AssignmentReplacement, BindingInitialization, BindingRegion, BlockItemKind, BlockPosition, CheckedCallSignature, ConditionalRegion, FinalOutputSlot},
    reference::{BlockOrdinal, DirectDestinationIdentity, FunctionCallSites, OccurrenceEdge, OccurrenceNode, OccurrenceOrdinal, OccurrenceParent, OccurrenceStructure, PlainNameIdentity},
    symbolic_integer::{IntegerCutUnion, IntegerIntersection, IntegerSet},
    typecheck::is_integer_type,
    BinaryOperator, ReferenceBindingId, ScalarExpression, ScalarType, UnaryOperator,
};
use super::{symbolic_integer::IntegerRelation, reference::CheckerIntegerCallArgument};

#[cfg(feature = "internal-checker")]
use super::symbolic_integer::{consecutive_integer_cuts, IntegerShowConstraints};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum CheckerPredicate {
    Boolean(bool),
    #[cfg_attr(not(feature = "internal-checker"), allow(dead_code))]
    NamedBoolEntry { binding: ReferenceBindingId, value: bool },
    #[cfg_attr(not(feature = "internal-checker"), allow(dead_code))]
    ProofReflexiveBranch(bool),
    #[cfg_attr(not(feature = "internal-checker"), allow(dead_code))]
    ProofEntryRelation { left: ReferenceBindingId, right: ReferenceBindingId, ty: ScalarType, relation: IntegerRelation, reflected:bool, offset: BigInt },
    Integer(IntegerPredicate),
    EntryDomain { binding: ReferenceBindingId, values: IntegerSet },
    DirectiveDisjunction {
        binding: ReferenceBindingId, ty: ScalarType, atoms: [(IntegerRelation, BigInt); 2],
        #[cfg(feature = "internal-checker")]
        operands: [super::ByteSpan; 2],
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct IntegerPredicate {
    pub(super) binding: ReferenceBindingId,
    pub(super) ty: ScalarType,
    pub(super) operator: BinaryOperator,
    pub(super) bound: BigInt,
}

pub(super) struct IntegerComparison<'a> {
    pub(super) left: &'a ScalarExpression,
    pub(super) right: &'a ScalarExpression,
    pub(super) name: &'a str,
    pub(super) operator: &'a BinaryOperator,
    pub(super) bound: Cow<'a, BigInt>,
}

impl<'a> IntegerComparison<'a> {
    pub(super) fn from_expression(expression: &'a ScalarExpression) -> Option<Self> {
        let ScalarExpression::Binary { operator, left, right, .. } = expression else {
            return None;
        };
        if !matches!(
            operator,
            BinaryOperator::Equal | BinaryOperator::NotEqual | BinaryOperator::Less
                | BinaryOperator::LessEqual | BinaryOperator::Greater | BinaryOperator::GreaterEqual
        ) {
            return None;
        }
        let ScalarExpression::Name { name, .. } = left.as_ref() else {
            return None;
        };
        let bound = concrete_integer_literal(right)?;
        Some(Self { left, right, name, operator, bound })
    }

    pub(super) fn typed(
        self,
        left_type: &ScalarType,
        right_type: &ScalarType,
        binding: ReferenceBindingId,
    ) -> Option<IntegerPredicate> {
        if left_type != right_type || !is_integer_type(left_type) {
            return None;
        }
        Some(IntegerPredicate {
            binding,
            ty: left_type.clone(),
            operator: self.operator.clone(),
            bound: self.bound.into_owned(),
        })
    }
}

pub(super) use super::typecheck::concrete_integer_literal;

pub(super) struct ImportedLocal<'a> {
    pub(super) position: usize,
    pub(super) values: ImportedIntegerValues<'a>,
    pub(super) guards: Vec<ImportedEntryGuard<'a>>,
}

#[cfg(feature = "internal-checker")]
pub(super) enum ImportedVerifiedReturn<'a> {
    Constant { values: &'a std::cell::OnceCell<Rc<IntegerSet>>, bound: &'a BigInt },
    EntryAlias(usize),
    EntryAffine { slot: usize, transform: &'a Rc<IntegerAffineTransform> },
    UnaryPartitions(&'a [IntegerReturnPartition]),
    PairPartitions(&'a ProjectedIntegerPair),
    ProductPartitions(&'a ProductReceipt),
}

#[derive(Clone, Copy)]
enum ImportedScalarArgument<'a> {
    Literal(&'a BigInt),
    Axis(usize),
}

pub(super) enum ImportedIntegerValues<'a> {
    Ready(IntegerSet, std::marker::PhantomData<&'a ()>),
    #[cfg(feature = "internal-checker")]
    Shared {
        result: ImportedVerifiedReturn<'a>,
        guards: &'a [ImportedEntryGuard<'a>],
        domain: Option<(usize, &'a IntegerSet)>,
        meter_rectangle: bool,
        full_ranked_meter: bool,
    },
    #[cfg(feature = "internal-checker")]
    Deferred {
        slot: usize,
        domain: &'a IntegerSet,
        issue: &'a mut dyn FnMut() -> Option<IntegerSet>,
    },
}

impl ImportedIntegerValues<'_> {
    pub(super) fn ready(values: IntegerSet) -> Self {
        Self::Ready(values, std::marker::PhantomData)
    }
}

#[derive(Clone)]
pub(super) struct ImportedEntryGuard<'a> {
    pub(super) slot: usize,
    pub(super) relation: IntegerRelation,
    pub(super) bound: &'a BigInt,
}

#[cfg(feature = "internal-checker")]
struct RootBranchSlot {
    block: BlockOrdinal,
    item: usize,
    parent: OccurrenceOrdinal,
    condition: OccurrenceOrdinal,
    output: Option<usize>,
}

trait ScopedAuthoredReturn<'a>: Copy {
    const ENABLED: bool;
    #[cfg(feature = "internal-checker")]
    const ALLOW_ORDINARY_INTEGER_LOCALS: bool = false;
    #[cfg(feature = "internal-checker")]
    fn allows_extended_scalar_locals(self) -> bool { false }
    #[cfg(feature = "internal-checker")]
    fn allows_snapshot_history(self) -> bool { false }
    #[cfg(feature = "internal-checker")]
    fn discards_closed_float_output(self) -> bool { false }
    #[cfg(feature = "internal-checker")]
    fn models_closed_radix(self)->bool {self.discards_closed_float_output()}
    #[cfg(feature = "internal-checker")]
    fn models_additive_frames(self) -> bool { false }
    #[cfg(feature = "internal-checker")]
    fn mixed_guard_plan(self) -> Option<&'a MixedGuardPlan> { None }
    #[cfg(feature = "internal-checker")]
    fn closed_unary_effect(self, _: OccurrenceOrdinal, _: ClosedUnaryKind) -> Option<&'a ClosedUnaryEffect> { None }
    #[cfg(feature = "internal-checker")]
    fn closed_fixed_float_read(self, _: OccurrenceOrdinal) -> Option<&'a ClosedFixedFloatRead> { None }
    #[cfg(feature = "internal-checker")]
    fn closed_scalar_float_read(self, _: OccurrenceOrdinal) -> bool { false }
    #[cfg(feature = "internal-checker")]
    fn closed_constant_float_output(self, _: OccurrenceOrdinal) -> bool { false }
    #[cfg(feature = "internal-checker")]
    fn closed_readonly_float_tail(self, _: OccurrenceOrdinal) -> Option<&'a ClosedReadonlyFloatTail> { None }
    #[cfg(feature = "internal-checker")]
    fn allows_context_history(self) -> bool { false }
    #[cfg(feature = "internal-checker")]
    fn allows_imported_condition_comparisons(self) -> bool { false }
    #[cfg(feature = "internal-checker")]
    fn allows_imported_boolean_entry(self) -> bool { false }
    fn allows_imported_condition_arithmetic(self) -> bool { false }
    #[cfg(feature = "internal-checker")]
    fn imported_enum_match_position(self) -> Option<usize> { None }
    #[cfg(feature = "internal-checker")]
    fn callable_history(self) -> Option<&'a std::cell::RefCell<CallableHistories<'a>>> { None }
    #[cfg(feature = "internal-checker")]
    fn startup_trace(self) -> Option<(&'a wosy_syntax::SourceIdentity, super::checker_project::failure_search::SharedStartupTrace)> { None }
    fn at(
        self, calls: &FunctionCallSites, block: BlockOrdinal, slot: FinalOutputSlot, ty: &ScalarType,
        roots: &IntegerRoots<'_>, path: &IntegerInputs,
    ) -> Option<&'a BigInt>;

    #[cfg(feature = "internal-checker")]
    fn prefer_legacy_root_compound(
        self, _: &FunctionCallSites, _: BlockOrdinal, _: OccurrenceOrdinal, _: &IntegerRoots<'_>,
    ) -> bool {
        false
    }

    #[cfg(feature = "internal-checker")]
    fn split_unprepared(
        self, _: &FunctionCallSites, _: RootBranchSlot, _: &IntegerRoots<'_>, _: IntegerInputs,
    ) -> Option<(IntegerInputs, IntegerInputs, Option<usize>)> {
        None
    }

    #[cfg(feature = "internal-checker")]
    const OBSERVE_RETURN: bool = false;

    #[cfg(feature = "internal-checker")]
    const OBSERVE_FIXED_ARRAY: bool = false;

    #[cfg(feature = "internal-checker")]
    const OBSERVE_RUNTIME_FIXED_INDEX: bool = false;

    #[cfg(feature = "internal-checker")]
    fn observe_runtime_fixed_index(
        self, _: &'a super::reference::CheckerOrdinaryScalarLocal, _: usize,
    ) -> Option<()> { None }

    #[cfg(feature = "internal-checker")]
    const OBSERVE_RESULT_PAIR: bool = false;

    #[cfg(feature = "internal-checker")]
    const OBSERVE_GROUPED_TERMINAL_SPLIT: bool = false;

    #[cfg(feature = "internal-checker")]
    fn observe_result_pair(
        self, _: &'a FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &IntegerRoots<'a>, _: &IntegerInputs,
    ) -> Option<()> { None }

    #[cfg(feature = "internal-checker")]
    fn take_fixed_array_entries(self) -> Option<(usize, IntegerInputs)> { None }

    #[cfg(feature = "internal-checker")]
    fn observe_fixed_array(
        self, _: &'a FunctionCallSites, _: FinalOutputSlot, _: &ScalarType, _: &IntegerRoots<'a>, _: &IntegerInputs,
    ) -> Option<()> { None }

    #[cfg(feature = "internal-checker")]
    const REQUIRE_TOTAL_RETURN: bool = false;

    #[cfg(feature = "internal-checker")]
    fn observe_return(
        self, _: FinalOutputSlot, _: IntegerReturn<'a>, _: &IntegerRoots<'a>, _: &IntegerInputs,
    ) -> Option<()> {
        Some(())
    }

    fn branch(
        self, _: &OccurrenceStructure, _: BlockOrdinal, _: FinalOutputSlot, _: usize, _: BlockOrdinal,
    ) -> Self {
        self
    }
}

impl<'a> ScopedAuthoredReturn<'a> for () {
    const ENABLED: bool = false;

    fn at(
        self, _: &FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &ScalarType,
        _: &IntegerRoots<'_>, _: &IntegerInputs,
    ) -> Option<&'a BigInt> {
        None
    }
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum CallableHistoryStep {
    Branch(wosy_syntax::ByteSpan, bool),
    ProviderBranch(usize, wosy_syntax::ByteSpan, bool),
    MatchArm(wosy_syntax::ByteSpan),
    ProviderMatchArm(usize, wosy_syntax::ByteSpan),
    Call(wosy_syntax::ByteSpan),
    Return(wosy_syntax::ByteSpan),
    ProviderCall(usize, wosy_syntax::ByteSpan),
    ProviderReturn(usize, wosy_syntax::ByteSpan),
    ObservedFloatTrace(usize),
}

#[cfg(feature = "internal-checker")]
struct CallableHistories<'a> {
    shared: bool,
    nodes: Vec<(usize, CallableHistoryStep)>,
    interned: HashMap<(usize, CallableHistoryStep), usize>,
    work: &'a std::cell::Cell<usize>,
    outgoing_call: Option<Vec<CallableHistoryStep>>,
    scalar_return_steps: Option<Vec<ReturnHistory>>,
    unit_return_arity: Option<usize>,
    unit_return_paths: Option<Vec<UnitHistoryPiece>>,
    received_unit_paths: Option<Vec<UnitHistoryPiece>>,
    step_owner: Option<usize>,
    stopped: bool,
}

#[cfg(feature = "internal-checker")]
pub(super) enum ReturnHistory { Detached(Vec<CallableHistoryStep>), Shared(usize) }

#[cfg(feature = "internal-checker")]
impl CallableHistories<'_> {
    fn retained(&self, node: usize) -> Option<ReturnHistory> {
        if self.shared { Some(ReturnHistory::Shared(node)) }
        else { Some(ReturnHistory::Detached(self.steps(node)?)) }
    }

    fn resume_history(&mut self, row: &mut IntegerRow, suffix: &ReturnHistory) -> Option<()> {
        match suffix {
            ReturnHistory::Shared(node) if self.shared => row.callable_history = *node,
            ReturnHistory::Detached(steps) if !self.shared => {
                self.charge(steps.len())?;
                for step in steps { self.append(row, *step); }
            }
            _ => return None,
        }
        Some(())
    }

    fn charge(&self, amount: usize) -> Option<()> {
        let mut work = self.work.get();
        charge_call_work(&mut work, amount)?;
        self.work.set(work);
        Some(())
    }

    fn boundary(&self, span: wosy_syntax::ByteSpan, returned: bool) -> CallableHistoryStep {
        match (self.step_owner, returned) {
            (None, false) => CallableHistoryStep::Call(span),
            (None, true) => CallableHistoryStep::Return(span),
            (Some(owner), false) => CallableHistoryStep::ProviderCall(owner, span),
            (Some(owner), true) => CallableHistoryStep::ProviderReturn(owner, span),
        }
    }

    fn append(&mut self, row: &mut IntegerRow, step: CallableHistoryStep) {
        let node = (row.callable_history, step);
        row.callable_history = *self.interned.entry(node).or_insert_with(|| {
            self.nodes.push(node);
            self.nodes.len()
        });
    }

    fn append_rows(&mut self, rows: &mut IntegerInputs, span: wosy_syntax::ByteSpan, arm: bool) -> Option<()> {
        self.charge(rows.0.len())?;
        let step = self.step_owner.map_or(CallableHistoryStep::Branch(span, arm),
            |owner| CallableHistoryStep::ProviderBranch(owner, span, arm));
        for row in &mut rows.0 { self.append(row, step); }
        Some(())
    }

    fn append_match_lane(&mut self, rows: &mut IntegerInputs, test: Option<(super::ByteSpan, bool)>, arm: super::ByteSpan) -> Option<()> {
        if let Some((condition, taken)) = test { self.append_rows(rows, condition, taken)?; }
        self.charge(rows.0.len())?;
        let step = self.step_owner.map_or(CallableHistoryStep::MatchArm(arm),
            |owner| CallableHistoryStep::ProviderMatchArm(owner, arm));
        for row in &mut rows.0 { self.append(row, step); }
        Some(())
    }

    fn steps(&self, mut id: usize) -> Option<Vec<CallableHistoryStep>> {
        let mut reversed = Vec::new();
        while id != 0 {
            self.charge(1)?;
            let (parent, step) = *self.nodes.get(id - 1)?;
            reversed.push(step);
            id = parent;
        }
        reversed.reverse();
        Some(reversed)
    }
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
pub(super) enum HistoryFrameEffects<'a> { None, ClosedBooleanRoot, ScopedContextualScalar, ScopedContextualAdditive, ClosedConditionalScalar, ClosedRadixUnit, ClosedAdditiveUnit, Snapshot, LexicalContext, ClosedFloatRoot(&'a ClosedFloatPlan), MixedFloatGuards(&'a MixedGuardPlan) }

#[cfg(feature = "internal-checker")]
#[derive(Default)]
pub(super) struct MixedGuardPlan {
    pub(super) readonly_bool_calls: std::collections::HashSet<OccurrenceOrdinal>,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ClosedUnaryKind { SignedFloat, NonnegativeIndex }

#[cfg(feature = "internal-checker")]
pub(super) struct ClosedUnaryEffect {
    pub(super) site: OccurrenceOrdinal,
    pub(super) argument: OccurrenceOrdinal,
    pub(super) input: ScalarType,
    pub(super) kind: ClosedUnaryKind,
}

#[cfg(feature = "internal-checker")]
pub(super) struct ClosedFixedFloatRead {
    pub(super) site: OccurrenceOrdinal,
    pub(super) axes: [(OccurrenceOrdinal, u64); 2],
}

#[cfg(feature = "internal-checker")]
pub(super) struct ClosedReadonlyFloatTail {
    pub(super) site: OccurrenceOrdinal,
    pub(super) arguments: [(OccurrenceOrdinal, ScalarType); 2],
}

#[cfg(feature = "internal-checker")]
#[derive(Default)]
pub(super) struct ClosedFloatPlan {
    pub(super) calls: Vec<ClosedUnaryEffect>,
    pub(super) reads: Vec<ClosedFixedFloatRead>,
    pub(super) scalar_reads: Vec<OccurrenceOrdinal>,
    pub(super) constant_outputs: Vec<OccurrenceOrdinal>,
    pub(super) readonly_calls: Vec<ClosedReadonlyFloatTail>,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
struct TrackCallableHistory<'a, const ORDINARY_LOCALS: bool = false>(&'a std::cell::RefCell<CallableHistories<'a>>, HistoryFrameEffects<'a>);

#[cfg(feature = "internal-checker")]
impl<'a, const ORDINARY_LOCALS: bool> ScopedAuthoredReturn<'a> for TrackCallableHistory<'a, ORDINARY_LOCALS> {
    const ENABLED: bool = false;
    const ALLOW_ORDINARY_INTEGER_LOCALS: bool = ORDINARY_LOCALS;
    fn callable_history(self) -> Option<&'a std::cell::RefCell<CallableHistories<'a>>> { Some(self.0) }
    fn allows_snapshot_history(self) -> bool { matches!(self.1, HistoryFrameEffects::Snapshot) }
    fn discards_closed_float_output(self) -> bool { matches!(self.1, HistoryFrameEffects::ClosedFloatRoot(_)) }
    fn models_closed_radix(self)->bool {
        matches!(self.1,HistoryFrameEffects::ClosedFloatRoot(_) | HistoryFrameEffects::ClosedRadixUnit)
    }
    fn models_additive_frames(self) -> bool { matches!(self.1, HistoryFrameEffects::ClosedAdditiveUnit | HistoryFrameEffects::ScopedContextualAdditive) }
    fn mixed_guard_plan(self) -> Option<&'a MixedGuardPlan> {
        let HistoryFrameEffects::MixedFloatGuards(plan) = self.1 else { return None; };
        Some(plan)
    }
    fn closed_unary_effect(self, site: OccurrenceOrdinal, kind: ClosedUnaryKind) -> Option<&'a ClosedUnaryEffect> {
        let HistoryFrameEffects::ClosedFloatRoot(plan) = self.1 else { return None; };
        let index = plan.calls.binary_search_by_key(&site.0, |effect| effect.site.0).ok()?;
        plan.calls.get(index).filter(|effect| effect.kind == kind)
    }
    fn closed_fixed_float_read(self, site: OccurrenceOrdinal) -> Option<&'a ClosedFixedFloatRead> {
        let HistoryFrameEffects::ClosedFloatRoot(plan) = self.1 else { return None; };
        let index = plan.reads.binary_search_by_key(&site.0, |effect| effect.site.0).ok()?;
        plan.reads.get(index)
    }
    fn closed_scalar_float_read(self, site: OccurrenceOrdinal) -> bool {
        let HistoryFrameEffects::ClosedFloatRoot(plan) = self.1 else { return false; };
        plan.scalar_reads.binary_search_by_key(&site.0, |entry| entry.0).is_ok()
    }
    fn closed_constant_float_output(self, site: OccurrenceOrdinal) -> bool {
        let HistoryFrameEffects::ClosedFloatRoot(plan) = self.1 else { return false; };
        plan.constant_outputs.binary_search_by_key(&site.0, |entry| entry.0).is_ok()
    }
    fn closed_readonly_float_tail(self, site: OccurrenceOrdinal) -> Option<&'a ClosedReadonlyFloatTail> {
        let HistoryFrameEffects::ClosedFloatRoot(plan) = self.1 else { return None; };
        let index = plan.readonly_calls.binary_search_by_key(&site.0, |effect| effect.site.0).ok()?;
        plan.readonly_calls.get(index)
    }
    fn allows_context_history(self) -> bool {
        matches!(self.1, HistoryFrameEffects::LexicalContext | HistoryFrameEffects::ScopedContextualScalar | HistoryFrameEffects::ScopedContextualAdditive)
    }
    fn allows_extended_scalar_locals(self) -> bool {
        matches!(self.1, HistoryFrameEffects::ScopedContextualScalar | HistoryFrameEffects::ScopedContextualAdditive | HistoryFrameEffects::ClosedConditionalScalar)
    }
    fn at(self, _: &FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &ScalarType,
        _: &IntegerRoots<'_>, _: &IntegerInputs) -> Option<&'a BigInt> { None }
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
struct OrderedRootConditions<'a, const EXACT_COMPOUND: bool = false, const ORDINARY_LOCALS: bool = false>(&'a super::ScalarBlock, bool);

#[cfg(feature = "internal-checker")]
impl<'a, const EXACT_COMPOUND: bool, const ORDINARY_LOCALS: bool> ScopedAuthoredReturn<'a>
    for OrderedRootConditions<'a, EXACT_COMPOUND, ORDINARY_LOCALS>
{
    const ENABLED: bool = false;
    const ALLOW_ORDINARY_INTEGER_LOCALS: bool = ORDINARY_LOCALS;
    fn allows_extended_scalar_locals(self) -> bool { ORDINARY_LOCALS && self.1 }

    fn at(
        self, _: &FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &ScalarType,
        _: &IntegerRoots<'_>, _: &IntegerInputs,
    ) -> Option<&'a BigInt> {
        None
    }

    fn prefer_legacy_root_compound(
        self, calls: &FunctionCallSites, block: BlockOrdinal, condition: OccurrenceOrdinal, roots: &IntegerRoots<'_>,
    ) -> bool {
        // A root-level pair of formal/literal cuts was already supported.
        // Keep the existing compact union path, notably for repeated ORs
        // that cover the whole type without creating any alternative rows.
        if !ORDINARY_LOCALS || !EXACT_COMPOUND || block != calls.structure.root || !calls.assignments.is_empty() {
            return false;
        }
        use super::reference::CheckerOrdinaryBoolean as Boolean;
        let Some(Boolean::Or(operands) | Boolean::And(operands)) =
            calls.structure.checker_ordinary_booleans.get(&condition) else { return false; };
        let Some(formals) = calls.boundary.checker_parameter_bindings.as_deref() else { return false; };
        operands.iter().all(|operand| {
            let Boolean::Integer(predicate) = operand else { return false; };
            roots.lookup(&predicate.binding)
                .is_some_and(|(axis, _)| formals.get(axis) == Some(&predicate.binding))
        })
    }

    fn split_unprepared(
        self, calls: &FunctionCallSites, slot: RootBranchSlot, roots: &IntegerRoots<'_>, path: IntegerInputs,
    ) -> Option<(IntegerInputs, IntegerInputs, Option<usize>)> {
        let structure = &calls.structure;
        if slot.block != structure.root || structure.blocks.get(slot.block.0)?.span != self.0.span
            || !calls.assignments.is_empty()
        {
            return None;
        }
        let super::ScalarBlockItem::Expression(branch) = self.0.items.get(slot.item)? else { return None; };
        let edge = match slot.output {
            Some(output) => OccurrenceEdge::FinalOutput { item: slot.item, output },
            None => OccurrenceEdge::ExpressionItem { item: slot.item },
        };
        if structure.edges.get(&(OccurrenceParent::Block(slot.block), edge))
            != Some(&OccurrenceNode::Expression(slot.parent))
        {
            return None;
        }
        let child = |parent, edge| match structure.edges.get(&(OccurrenceParent::Expression(parent), edge)) {
            Some(OccurrenceNode::Expression(ordinal)) => Some(*ordinal),
            _ => None,
        };
        let condition = match branch {
            ScalarExpression::If { condition, .. } | ScalarExpression::UnitIf { condition, .. } => condition,
            _ => return None,
        };
        let ScalarExpression::Binary { operator, left, right, .. } = condition.as_ref() else {
            return None;
        };
        let conjunction = match operator {
            BinaryOperator::Or => false,
            BinaryOperator::And if EXACT_COMPOUND => true,
            _ => return None,
        };
        if child(slot.parent, OccurrenceEdge::Condition) != Some(slot.condition)
            || structure.checked_types.expressions.get(&slot.condition) != Some(&ScalarType::Bool)
        {
            return None;
        }
        let atom = |expression, edge| {
            let ordinal = child(slot.condition, edge)?;
            if structure.checked_types.expressions.get(&ordinal) != Some(&ScalarType::Bool) {
                return None;
            }
            let comparison = IntegerComparison::from_expression(expression)?;
            let left = child(ordinal, OccurrenceEdge::BinaryLeft)?;
            let right = child(ordinal, OccurrenceEdge::BinaryRight)?;
            let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(left)? else { return None; };
            let (axis, ty) = roots.lookup(binding)?;
            if calls.boundary.checker_parameter_bindings.as_deref()?.get(axis) != Some(binding)
                || !is_integer_type(ty)
                || structure.checked_types.expressions.get(&left) != Some(ty)
                || structure.checked_types.expressions.get(&right) != Some(ty)
            {
                return None;
            }
            Some((axis, ty, comparison.operator, comparison.bound))
        };
        let (axis, ty, left_operator, left_bound) = atom(left.as_ref(), OccurrenceEdge::BinaryLeft)?;
        let (other_axis, other_ty, right_operator, right_bound) = atom(right.as_ref(), OccurrenceEdge::BinaryRight)?;
        if !conjunction && axis != other_axis && !EXACT_COMPOUND {
            return None;
        }
        let (min, max) = super::typecheck::integer_bounds(ty)?;
        let other_bounds = if ty == other_ty { None } else { Some(super::typecheck::integer_bounds(other_ty)?) };
        let (other_min, other_max) = other_bounds.as_ref().map_or((&min, &max), |(lo, hi)| (lo, hi));
        if left_bound.as_ref() < &min || left_bound.as_ref() > &max
            || right_bound.as_ref() < other_min || right_bound.as_ref() > other_max
        {
            return None;
        }
        if conjunction {
            let (left_true, left_false) = path.split_axis(axis, left_operator, &left_bound)?;
            let (yes, right_false) = left_true.split_axis(other_axis, right_operator, &right_bound)?;
            return Some((yes, left_false.join(right_false, Some(axis)), Some(axis)));
        }
        if axis != other_axis {
            let (left_true, left_false) = path.split_axis(axis, left_operator, &left_bound)?;
            let (right_true, no) = left_false.split_axis(other_axis, right_operator, &right_bound)?;
            return Some((left_true.join(right_true, Some(axis)), no, Some(axis)));
        }
        let accepted = IntegerCutUnion::new(
            (IntegerRelation::from_operator(left_operator)?, &left_bound),
            (IntegerRelation::from_operator(right_operator)?, &right_bound), (&min, &max),
        );
        let (yes, no) = path.split_partition(axis, &accepted);
        Some((yes.refresh_order_domains()?, no.refresh_order_domains()?, Some(axis)))
    }
}

#[cfg(feature = "internal-checker")]
pub(super) struct SymbolicLiteralFailure<'a> {
    pub(super) output: super::ByteSpan,
    pub(super) returned: BigInt,
    pub(super) witness_outside_domain: bool,
    pub(super) state: IntegerInputs,
    pub(super) axes: Vec<(&'a ReferenceBindingId, &'a ScalarType)>,
}

#[cfg(feature = "internal-checker")]
impl<'a> SymbolicLiteralFailure<'a> {
    fn from_local(
        slot: FinalOutputSlot, roots: &IntegerRoots<'a>, row: &IntegerRow, axis: usize,
        returned: Cow<'_, BigInt>, work: &mut usize,
    ) -> Option<Self> {
        charge_call_work(work, row.len().saturating_add(row.equal_axes().len()).saturating_add(2))?;
        row.charge_affine_replacement(axis, 1, work)?;
        charge_call_work(work, 0)?;
        let mut preimage = row.clone();
        preimage.replace_domain(axis, Rc::new(IntegerSet::singleton(returned.as_ref())));
        Some(Self::from_row(slot, roots, &preimage, None, returned, None))
    }

    fn from_row(
        slot: FinalOutputSlot, roots: &IntegerRoots<'a>, row: &IntegerRow, axis: Option<usize>,
        returned: Cow<'_, BigInt>, entry: Option<(usize, &BigInt)>,
    ) -> Self {
        let mut state = row[..roots.parameters].to_vec();
        if let Some((axis, value)) = entry {
            state[axis] = Rc::new(IntegerSet::singleton(value));
        }
        if let Some(axis) = axis {
            state[axis] = Rc::new(IntegerSet::singleton(returned.as_ref()));
        }
        Self { output: slot.span, returned: returned.into_owned(), witness_outside_domain: false, state: IntegerInputs::from_cells(vec![state]),
            axes: roots.axes[..roots.parameters].to_vec() }
    }
}

#[cfg(feature = "internal-checker")]
fn symbolic_return_axis(value: IntegerReturn<'_>, roots: &IntegerRoots<'_>) -> Option<Option<usize>> {
    match value {
        IntegerReturn::Const(_) => Some(None),
        IntegerReturn::Alias(binding) => {
            let (axis, _) = roots.lookup(binding)?;
            (axis < roots.parameters).then_some(Some(axis))
        }
    }
}

#[cfg(feature = "internal-checker")]
pub(super) struct SymbolicLiteralCheck<'a, 'body> {
    pub(super) relation: IntegerRelation,
    pub(super) bound: &'a BigInt,
    pub(super) failure: Option<SymbolicLiteralFailure<'body>>,
}

#[cfg(feature = "internal-checker")]
struct BatchedLiteralEvidence<'a, 'body, 'observation> {
    returned: bool,
    work: usize,
    pending: usize,
    checks: &'observation mut [SymbolicLiteralCheck<'a, 'body>],
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
struct OrderedRootLiteralProofs<'a, 'bound, 'checks, 'observation, const STEP_FIRST: bool, const PURE: bool> {
    conditions: OrderedRootConditions<'a, false, PURE>,
    observed: &'observation std::cell::RefCell<BatchedLiteralEvidence<'bound, 'a, 'checks>>,
}

#[cfg(feature = "internal-checker")]
impl<'a, 'bound, const STEP_FIRST: bool, const PURE: bool> ScopedAuthoredReturn<'a>
    for OrderedRootLiteralProofs<'a, 'bound, '_, '_, STEP_FIRST, PURE> {
    const ENABLED: bool = false;
    const OBSERVE_RETURN: bool = true;
    const ALLOW_ORDINARY_INTEGER_LOCALS: bool = PURE;
    const REQUIRE_TOTAL_RETURN: bool = PURE;

    fn allows_extended_scalar_locals(self) -> bool { PURE }

    fn at(
        self, _: &FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &ScalarType,
        _: &IntegerRoots<'_>, _: &IntegerInputs,
    ) -> Option<&'a BigInt> {
        None
    }

    fn split_unprepared(
        self, calls: &FunctionCallSites, slot: RootBranchSlot, roots: &IntegerRoots<'_>, path: IntegerInputs,
    ) -> Option<(IntegerInputs, IntegerInputs, Option<usize>)> {
        self.conditions.split_unprepared(calls, slot, roots, path)
    }

    fn observe_return(
        self, slot: FinalOutputSlot, value: IntegerReturn<'a>, roots: &IntegerRoots<'a>, path: &IntegerInputs,
    ) -> Option<()> {
        observe_batched_literal_returns::<STEP_FIRST, PURE>(&mut self.observed.borrow_mut(), slot, value, roots, path)
    }
}

#[cfg(feature = "internal-checker")]
fn observe_batched_literal_returns<'a, 'bound, const STEP_FIRST: bool, const PURE: bool>(
    observed: &mut BatchedLiteralEvidence<'bound, 'a, '_>, slot: FinalOutputSlot, value: IntegerReturn<'a>,
    roots: &IntegerRoots<'a>, path: &IntegerInputs,
) -> Option<()> {
    let axis = if PURE {
        match value {
            IntegerReturn::Const(_) => None,
            IntegerReturn::Alias(binding) => Some(roots.lookup(binding)?.0),
        }
    } else {
        symbolic_return_axis(value, roots)?
    };
    observed.returned = true;
    let BatchedLiteralEvidence { pending, checks, work, .. } = observed;
    if *pending == 0 {
        return Some(());
    }
    for row in &path.0 {
        let (domain, low, high) = match value {
            IntegerReturn::Const(value) => (None, value, value),
            IntegerReturn::Alias(_) => {
                let domain = row.get(axis?)?;
                let (low, high) = domain.extremes()?;
                (Some(domain), low, high)
            }
        };
        let rejected_point = |relation: IntegerRelation, bound: &'bound BigInt| {
            let rejected = relation.complement();
            if rejected.accepts(low.cmp(bound)) {
                Some(low)
            } else if rejected.accepts(high.cmp(bound)) {
                Some(high)
            } else if rejected.accepts(std::cmp::Ordering::Equal) && domain.is_some_and(|domain|
                low < bound && bound < high && domain.covers_closed(bound, bound))
            {
                Some(bound)
            } else {
                None
            }
        };
        let checks = if STEP_FIRST {
            let (step, goals) = checks.split_first_mut()?;
            if let Some(witness) = rejected_point(step.relation, step.bound) {
                step.failure = Some(SymbolicLiteralFailure::from_row(slot, roots, row, axis, Cow::Borrowed(witness), None));
                *pending = 0;
                return Some(());
            }
            goals
        } else {
            &mut **checks
        };
        if PURE { charge_call_work(work, checks.len())?; }
        for check in checks.iter_mut().filter(|check| check.failure.is_none()) {
            if let Some(witness) = rejected_point(check.relation, check.bound) {
                check.failure = Some(match axis {
                    Some(axis) if PURE && axis >= roots.parameters =>
                        SymbolicLiteralFailure::from_local(slot, roots, row, axis, Cow::Borrowed(witness), work)?,
                    _ => SymbolicLiteralFailure::from_row(slot, roots, row, axis, Cow::Borrowed(witness), None),
                });
                *pending -= 1;
            }
        }
        if *pending == 0 || axis.is_none() {
            break;
        }
    }
    Some(())
}

#[cfg(feature = "internal-checker")]
pub(super) enum SymbolicProofPoint<'a> {
    Lower,
    Upper,
    Bound(&'a BigInt),
}

#[cfg(feature = "internal-checker")]
type SymbolicProofSelect<'a> = dyn FnMut(&BigInt, &BigInt, Option<&IntegerSet>) -> Option<SymbolicProofPoint<'a>> + 'a;

#[cfg(feature = "internal-checker")]
struct MultipleProofEvidence<'a, 'check, 'bound> {
    select_witness: &'check mut SymbolicProofSelect<'bound>,
    returned: bool,
    failure: Option<SymbolicLiteralFailure<'a>>,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
struct OrderedRootMultipleProof<'a, 'check, 'observation, 'bound> {
    conditions: OrderedRootConditions<'a>,
    observed: &'observation std::cell::RefCell<MultipleProofEvidence<'a, 'check, 'bound>>,
}

#[cfg(feature = "internal-checker")]
impl<'a> ScopedAuthoredReturn<'a> for OrderedRootMultipleProof<'a, '_, '_, '_> {
    const ENABLED: bool = false;
    const OBSERVE_RETURN: bool = true;

    fn at(
        self, _: &FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &ScalarType,
        _: &IntegerRoots<'_>, _: &IntegerInputs,
    ) -> Option<&'a BigInt> {
        None
    }

    fn split_unprepared(
        self, calls: &FunctionCallSites, slot: RootBranchSlot, roots: &IntegerRoots<'_>, path: IntegerInputs,
    ) -> Option<(IntegerInputs, IntegerInputs, Option<usize>)> {
        self.conditions.split_unprepared(calls, slot, roots, path)
    }

    fn observe_return(
        self, slot: FinalOutputSlot, value: IntegerReturn<'a>, roots: &IntegerRoots<'a>, path: &IntegerInputs,
    ) -> Option<()> {
        let axis = symbolic_return_axis(value, roots)?;
        let mut observed = self.observed.borrow_mut();
        let MultipleProofEvidence { select_witness, returned, failure } = &mut *observed;
        for row in &path.0 {
            *returned = true;
            let (lo, hi, domain) = match value {
                IntegerReturn::Const(value) => (value, value, None),
                IntegerReturn::Alias(_) => {
                    let domain = row.get(axis?)?;
                    let (lo, hi) = domain.extremes()?;
                    (lo, hi, Some(domain.as_ref()))
                }
            };
            if let Some(point) = select_witness(lo, hi, domain) {
                let point = match point {
                    SymbolicProofPoint::Lower => lo,
                    SymbolicProofPoint::Upper => hi,
                    SymbolicProofPoint::Bound(point) => point,
                };
                *failure = Some(SymbolicLiteralFailure::from_row(slot, roots, row, axis, Cow::Borrowed(point), None));
            }
            if axis.is_none() {
                break;
            }
        }
        Some(())
    }
}

#[cfg(feature = "internal-checker")]
struct LiteralGuardAtReturn<'a> {
    axis: usize,
    relation: IntegerRelation,
    bound: &'a BigInt,
    nonfailure: Option<IntegerCutUnion<'a>>,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
pub(super) enum QuantifiedIntegerReturn<'a> {
    Vacuous,
    Impossible,
    Output(&'a IntegerShowConstraints<'static>),
    Comparison(Option<&'a IntegerShowConstraints<'static>>, IntegerRelation, &'a BigInt),
    Avoiding(Option<&'a IntegerShowConstraints<'static>>, &'a IntegerSet),
    EntryWitness {
        slot: usize, relation: IntegerRelation, domain: &'a IntegerSet, bounds: Option<&'a IntegerShowConstraints<'static>>,
        translation: Option<(&'a BigInt, &'a ScalarType)>,
    },
}

#[cfg(feature = "internal-checker")]
impl<'a> QuantifiedIntegerReturn<'a> {
    pub(super) fn exclusions(self) -> Option<&'a IntegerSet> {
        match self {
            Self::Avoiding(_, excluded) => Some(excluded),
            _ => None,
        }
    }

    pub(super) fn uses_entry(self) -> bool { matches!(self, Self::EntryWitness { .. }) }

    fn witness_value<'point>(
        original: &'point BigInt, translation: Option<(&BigInt, &ScalarType)>, work: &mut usize,
    ) -> Option<Cow<'point, BigInt>> {
        let Some((offset, ty)) = translation else { return Some(Cow::Borrowed(original)); };
        charge_call_work(work, 1)?;
        let translated = original + offset;
        super::typecheck::integer_literal_fits_type(&translated, ty).then_some(Cow::Owned(translated))
    }

    pub(super) fn rejected_at_call(self, returned: &BigInt, arguments: &[&BigInt], work: &mut usize)
        -> Option<Option<bool>>
    {
        if let Self::EntryWitness { slot, relation, domain, bounds, translation } = self {
            if !matches!(arguments.len(), 1 | 2) { return None; }
            let entry = arguments.get(slot)?;
            let depth = (usize::BITS - domain.interval_count().leading_zeros()) as usize + 1;
            charge_call_work(work, depth.saturating_add(1))?;
            let witness = Self::witness_value(entry, translation, work)?;
            if !domain.covers_closed(witness.as_ref(), witness.as_ref()) { return Some(Some(true)); }
            charge_call_work(work, 1usize.saturating_add(bounds.map_or(0, IntegerShowConstraints::interval_lookup_work)))?;
            return Some((!relation.accepts(returned.cmp(witness.as_ref()))
                || bounds.is_some_and(|bounds| !bounds.holds_value(returned))).then_some(false));
        }
        Some(self.rejected_point(returned, returned, work)?.map(|_| false))
    }

    pub(super) fn rejected_point<'point>(self, low: &'point BigInt, high: &'point BigInt, work: &mut usize) -> Option<Option<&'point BigInt>>
    where Self: 'point,
    {
        let failure = match self {
            Self::EntryWitness { .. } => return None,
            Self::Vacuous => { charge_call_work(work, 1)?; None }
            Self::Impossible => { charge_call_work(work, 1)?; Some(low) }
            Self::Output(bounds) => {
                charge_call_work(work, bounds.interval_lookup_work())?;
                bounds.first_violation_in_interval(low, high)
            }
            Self::Comparison(bounds, relation, bound) => {
                charge_call_work(work, 3 + bounds.map_or(0, IntegerShowConstraints::interval_lookup_work))?;
                let rejected = relation.complement();
                bounds.and_then(|bounds| bounds.first_violation_in_interval(low, high))
                    .or_else(|| rejected.accepts(low.cmp(bound)).then_some(low))
                    .or_else(|| rejected.accepts(high.cmp(bound)).then_some(high))
                    .or_else(|| (rejected.accepts(std::cmp::Ordering::Equal) && low < bound && bound < high).then_some(bound))
            }
            Self::Avoiding(bounds, excluded) => {
                let depth = (usize::BITS - excluded.interval_count().leading_zeros()) as usize + 1;
                charge_call_work(work, depth.saturating_add(bounds.map_or(0, IntegerShowConstraints::interval_lookup_work)))?;
                bounds.and_then(|bounds| bounds.first_violation_in_interval(low, high))
                    .or_else(|| excluded.first_intersection_point(low, high))
            }
        };
        Some(failure)
    }
}

#[cfg(feature = "internal-checker")]
fn rejected_independent_witness_pair<'a>(
    result: &'a IntegerSet, witness: (&'a BigInt, &'a BigInt),
    relation: IntegerRelation, work: &mut usize,
) -> Option<Option<(&'a BigInt, &'a BigInt)>> {
    use std::cmp::Ordering::{Equal, Greater, Less};
    let (low, high) = result.extremes()?;
    charge_call_work(work, 3)?;
    if !relation.accepts(Less) && low < witness.1 { return Some(Some((low, witness.1))); }
    if !relation.accepts(Greater) && high > witness.0 { return Some(Some((high, witness.0))); }
    if !relation.accepts(Equal) {
        let depth = (usize::BITS - result.interval_count().leading_zeros()) as usize + 1;
        charge_call_work(work, depth)?;
        return Some(result.first_intersection_point(witness.0, witness.1).map(|point| (point, point)));
    }
    Some(None)
}

#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn paired_witness_extrema_and_sparse_collision_match_small_point_oracle() {
    let relation = |operator| IntegerRelation::from_operator(&operator).unwrap();
    let never = relation(BinaryOperator::Equal).intersection(relation(BinaryOperator::NotEqual));
    let relations = [
        never, never.complement(), relation(BinaryOperator::Equal), relation(BinaryOperator::NotEqual),
        relation(BinaryOperator::Less), relation(BinaryOperator::LessEqual),
        relation(BinaryOperator::Greater), relation(BinaryOperator::GreaterEqual),
    ];
    for mask in 1u8..32 {
        let points = (-2..=2).zip(0..5).filter(|(_, bit)| mask & (1 << bit) != 0)
            .map(|(value, _)| BigInt::from(value)).collect::<Vec<_>>();
        let result = points.iter().fold(IntegerSet::default(), |set, point| set.join(IntegerSet::singleton(point)));
        for lower in -2..=2 {
            for upper in lower..=2 {
                let (low, high) = (BigInt::from(lower), BigInt::from(upper));
                for relation in relations {
                    let expected = points.iter().any(|point| (lower..=upper).any(|candidate|
                        !relation.accepts(point.cmp(&BigInt::from(candidate)))));
                    let actual = rejected_independent_witness_pair(&result, (&low, &high), relation, &mut 0).unwrap();
                    assert_eq!(actual.is_some(), expected);
                    if let Some((returned, candidate)) = actual {
                        assert!(points.contains(returned) && &low <= candidate && candidate <= &high);
                        assert!(!relation.accepts(returned.cmp(candidate)));
                    }
                }
            }
        }
    }
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
enum OrderedReturnedGoal<'a> {
    Literal(IntegerRelation, &'a BigInt),
    Entry(usize, IntegerRelation, &'a IntegerAffineTransform),
    Quantified(QuantifiedIntegerReturn<'a>),
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
struct OrderedRootLiteralProof<'a, 'observation, const TOTAL: bool> {
    conditions: OrderedRootConditions<'a, TOTAL>,
    goal: OrderedReturnedGoal<'observation>,
    guard: Option<&'observation LiteralGuardAtReturn<'observation>>,
    imported_binding: Option<&'a ReferenceBindingId>,
    qualified_conditional_return: bool,
    imported_relation_work: Option<&'observation std::cell::RefCell<usize>>,
    observed: &'observation std::cell::RefCell<(bool, Option<SymbolicLiteralFailure<'a>>)>,
}

#[cfg(feature = "internal-checker")]
impl<'a, const TOTAL: bool> ScopedAuthoredReturn<'a> for OrderedRootLiteralProof<'a, '_, TOTAL> {
    const ENABLED: bool = false;
    const OBSERVE_RETURN: bool = true;
    const REQUIRE_TOTAL_RETURN: bool = TOTAL;

    fn allows_imported_condition_comparisons(self) -> bool { self.qualified_conditional_return }
    fn allows_imported_condition_arithmetic(self) -> bool { self.qualified_conditional_return }

    fn at(
        self, _: &FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &ScalarType,
        _: &IntegerRoots<'_>, _: &IntegerInputs,
    ) -> Option<&'a BigInt> {
        None
    }

    fn split_unprepared(
        self, calls: &FunctionCallSites, slot: RootBranchSlot, roots: &IntegerRoots<'_>, path: IntegerInputs,
    ) -> Option<(IntegerInputs, IntegerInputs, Option<usize>)> {
        self.conditions.split_unprepared(calls, slot, roots, path)
    }

    fn observe_return(
        self, slot: FinalOutputSlot, value: IntegerReturn<'a>, roots: &IntegerRoots<'a>, path: &IntegerInputs,
    ) -> Option<()> {
        let axis = match (value, self.imported_binding) {
            // Admission already authenticated the two exact lexical return
            // occurrences. Do not require both to be the final imported slot
            // or collapse distinct lanes before checking their entry relation.
            (IntegerReturn::Alias(binding), Some(_)) if self.qualified_conditional_return =>
                Some(roots.lookup(binding)?.0),
            (IntegerReturn::Alias(binding), Some(expected)) if binding == expected => {
                let (axis, _) = roots.lookup(binding)?;
                if axis < roots.parameters { return None; }
                Some(axis)
            }
            (_, Some(_)) => return None,
            _ => symbolic_return_axis(value, roots)?,
        };
        let mut observed = self.observed.borrow_mut();
        if observed.1.is_some() {
            return Some(());
        }
        if let OrderedReturnedGoal::Entry(entry, relation, expected) = self.goal {
            let axis = axis?;
            let work = &mut *self.imported_relation_work?.borrow_mut();
            let input = roots.axes.get(..roots.parameters)?.get(entry)?;
            let (minimum, maximum) = super::typecheck::integer_bounds(input.1)?;
            for row in &path.0 {
                let domain = row.entry_domain(entry);
                charge_call_work(work, row.len().saturating_add(domain.interval_count()).saturating_add(1))?;
                expected.fits(domain, &minimum, &maximum)?;
                let actual_transform;
                let actual = if row.entry_alias(entry, axis) {
                    AxisProofValue::Identity
                } else if let Some(constant) = row.get(axis)?.singleton_value() {
                    AxisProofValue::Literal(constant)
                } else {
                    actual_transform = row.entry_affine(entry, axis)?;
                    AxisProofValue::Affine(&actual_transform)
                };
                observed.0 = true;
                if let Some((violated, returned)) = rejected_entry_relation(domain, actual, relation, expected, work)? {
                    let witness = violated.extremes()?.0;
                    observed.1 = Some(SymbolicLiteralFailure::from_row(
                        slot, roots, row, None, Cow::Owned(returned), Some((entry, witness)),
                    ));
                    break;
                }
            }
            return Some(());
        }
        if let OrderedReturnedGoal::Quantified(claim) = self.goal {
            let work = &mut *self.imported_relation_work?.borrow_mut();
            for row in &path.0 {
                observed.0 = true;
                if let QuantifiedIntegerReturn::EntryWitness { slot: witness_slot, relation, domain, bounds, translation } = claim {
                    if !matches!(roots.parameters, 1 | 2) || witness_slot >= roots.parameters { return None; }
                    if roots.parameters == 2 && (row.entry.is_some() || row.affine.is_some() || row.projected_from != 0
                        || !row.equal_axes().is_empty())
                    {
                        // Do not Cartesian-project a relational/imported row.
                        return None;
                    }
                    let independent = axis.filter(|&axis| !row.entry_alias(witness_slot, axis));
                    if independent.is_some() && roots.parameters != 2 { return None; }
                    let independent_result = match independent { Some(axis) => Some(row.get(axis)?), None => None };
                    let entry = row.entry_domain(witness_slot);
                    let bounds_violation = if let (Some(result), Some(bounds)) = (independent_result, bounds) {
                        let mut bad = None;
                        for (low, high) in result.intervals() {
                            charge_call_work(work, bounds.interval_lookup_work())?;
                            bad = bounds.first_violation_in_interval(low, high);
                            if bad.is_some() { break; }
                        }
                        bad
                    } else { None };
                    let depth = (usize::BITS - domain.interval_count().leading_zeros()) as usize + 1;
                    for (low, high) in entry.intervals() {
                        charge_call_work(work, depth.saturating_add(1))?;
                        let witness_low = QuantifiedIntegerReturn::witness_value(low, translation, work)?;
                        let witness_high = QuantifiedIntegerReturn::witness_value(high, translation, work)?;
                        let outside = domain.first_uncovered_in_interval(witness_low.as_ref(), witness_high.as_ref());
                        if translation.is_some() { charge_call_work(work, 1)?; }
                        let inversion = |witness: &BigInt| translation.map_or_else(|| witness.clone(), |(offset, _)| witness - offset);
                        if let Some(result) = independent_result {
                            let rejected = if let Some(point) = &outside {
                                Some((result.extremes()?.0, point))
                            } else if let Some(returned) = bounds_violation {
                                Some((returned, witness_low.as_ref()))
                            } else {
                                rejected_independent_witness_pair(result, (witness_low.as_ref(), witness_high.as_ref()),
                                    relation, work)?
                            };
                            if let Some((returned, witness)) = rejected {
                                charge_call_work(work, roots.parameters.saturating_add(1))?;
                                let point = inversion(witness);
                                let mut failure = SymbolicLiteralFailure::from_row(
                                    slot, roots, row, independent, Cow::Borrowed(returned), Some((witness_slot, &point)),
                                );
                                failure.witness_outside_domain = outside.is_some();
                                observed.1 = Some(failure);
                                break;
                            }
                            continue;
                        }
                        let point = if let Some(point) = &outside {
                            Some(Cow::Owned(inversion(point)))
                        } else {
                            charge_call_work(work, 3usize.saturating_add(bounds.map_or(0, IntegerShowConstraints::interval_lookup_work)))?;
                            match value {
                                IntegerReturn::Const(returned) => {
                                    if bounds.is_some_and(|bounds| !bounds.holds_value(returned)) {
                                        Some(Cow::Borrowed(low))
                                    } else {
                                        let rejected = relation.complement();
                                        [(low, &witness_low), (high, &witness_high)].into_iter()
                                            .find_map(|(point, witness)| rejected.accepts(returned.cmp(witness.as_ref())).then_some(Cow::Borrowed(point)))
                                            .or_else(|| (witness_low.as_ref() < returned && returned < witness_high.as_ref()
                                                && rejected.accepts(std::cmp::Ordering::Equal)).then(|| Cow::Owned(inversion(returned))))
                                    }
                                }
                                IntegerReturn::Alias(_) => {
                                    // On the same entry axis, x cmp (x+offset)
                                    // is constant for every checked value.
                                    if !relation.accepts(low.cmp(witness_low.as_ref())) { Some(Cow::Borrowed(low)) }
                                    else { bounds.and_then(|bounds| bounds.first_violation_in_interval(low, high)).map(Cow::Borrowed) }
                                }
                            }
                        };
                        if let Some(point) = point {
                            charge_call_work(work, roots.parameters.saturating_add(1))?;
                            let returned = match value { IntegerReturn::Const(returned) => returned, IntegerReturn::Alias(_) => point.as_ref() };
                            let mut failure = SymbolicLiteralFailure::from_row(slot, roots, row, None, Cow::Borrowed(returned), Some((witness_slot, point.as_ref())));
                            failure.witness_outside_domain = outside.is_some();
                            observed.1 = Some(failure);
                            break;
                        }
                    }
                    if observed.1.is_some() { break; }
                    continue;
                }
                let witness = match (value, axis) {
                    (IntegerReturn::Const(value), None) => claim.rejected_point(value, value, work)?,
                    (IntegerReturn::Alias(_), Some(axis)) => {
                        let mut found = None;
                        for (low, high) in row.get(axis)?.intervals() {
                            if let Some(point) = claim.rejected_point(low, high, work)? {
                                found = Some(point);
                                break;
                            }
                        }
                        found
                    }
                    _ => return None,
                };
                if let Some(point) = witness {
                    charge_call_work(work, roots.parameters.saturating_add(1))?;
                    observed.1 = Some(SymbolicLiteralFailure::from_row(slot, roots, row, axis, Cow::Owned(point.clone()), None));
                    break;
                }
            }
            return Some(());
        }
        let OrderedReturnedGoal::Literal(relation, bound) = self.goal else { return None; };
        let rejected = relation.complement();
        let mut applicable = self.guard.is_none();
        let mut failing = None;
        for row in &path.0 {
            if let Some(guard) = self.guard.filter(|guard| Some(guard.axis) == axis) {
                let (admitted, value) = row.get(guard.axis)?
                    .first_guarded_failure((guard.relation, guard.bound), guard.nonfailure.as_ref()?);
                applicable |= admitted;
                if let Some(value) = value {
                    failing = Some((row, Cow::Owned(value), None));
                    break;
                }
                continue;
            }
            let entry = if let Some(guard) = self.guard {
                let Some(point) = row.get(guard.axis)?.first_comparison_point(guard.relation, guard.bound) else {
                    continue;
                };
                applicable = true;
                Some((guard.axis, point))
            } else {
                None
            };
            let returned = match (value, axis) {
                (IntegerReturn::Const(value), _) => rejected.accepts(value.cmp(bound)).then_some(value),
                (IntegerReturn::Alias(_), Some(axis)) if axis >= roots.parameters => {
                    let result_domain = row.get(axis)?;
                    if let Some(work) = self.imported_relation_work {
                        charge_call_work(&mut work.borrow_mut(), result_domain.interval_count().saturating_add(1))?;
                        result_domain.first_comparison_point(rejected, bound)
                    } else {
                        let returned = result_domain.singleton_value()?;
                        rejected.accepts(returned.cmp(bound)).then_some(returned)
                    }
                }
                (IntegerReturn::Alias(_), Some(axis)) => row.get(axis)?.first_comparison_point(rejected, bound),
                _ => return None,
            };
            if let Some(returned) = returned {
                failing = Some((row, Cow::Borrowed(returned), entry));
                break;
            }
            if matches!(value, IntegerReturn::Const(_)) {
                break;
            }
        }
        observed.0 |= applicable;
        if let Some((row, returned, entry)) = failing {
            // The return is reported separately; the diagnostic state still
            // contains only the callable's entry coordinates.
            let entry_axis = axis.filter(|&axis| axis < roots.parameters);
            observed.1 = Some(match (self.imported_relation_work, axis) {
                (Some(work), Some(local)) if local >= roots.parameters =>
                    SymbolicLiteralFailure::from_local(slot, roots, row, local, returned, &mut work.borrow_mut())?,
                _ => SymbolicLiteralFailure::from_row(slot, roots, row, entry_axis, returned, entry),
            });
        }
        Some(())
    }
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
struct OrderedRootEntryEquality<'a, 'scope> {
    conditions: OrderedRootConditions<'a>,
    old: usize,
    guard: Option<(usize, IntegerRelation, &'scope BigInt)>,
    observed: &'scope std::cell::RefCell<(bool, Option<SymbolicLiteralFailure<'a>>)>,
}

#[cfg(feature = "internal-checker")]
impl<'a> ScopedAuthoredReturn<'a> for OrderedRootEntryEquality<'a, '_> {
    const ENABLED: bool = false;
    const OBSERVE_RETURN: bool = true;

    fn at(
        self, _: &FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &ScalarType,
        _: &IntegerRoots<'_>, _: &IntegerInputs,
    ) -> Option<&'a BigInt> {
        None
    }

    fn split_unprepared(
        self, calls: &FunctionCallSites, slot: RootBranchSlot, roots: &IntegerRoots<'_>, path: IntegerInputs,
    ) -> Option<(IntegerInputs, IntegerInputs, Option<usize>)> {
        self.conditions.split_unprepared(calls, slot, roots, path)
    }

    fn observe_return(
        self, slot: FinalOutputSlot, value: IntegerReturn<'a>, roots: &IntegerRoots<'a>, path: &IntegerInputs,
    ) -> Option<()> {
        let returned_axis = symbolic_return_axis(value, roots)?;
        let mut observed = self.observed.borrow_mut();
        if observed.1.is_some() {
            return Some(());
        }
        for row in &path.0 {
            let restricted = self.guard.map(|(axis, relation, bound)| {
                let original = row[axis].as_ref();
                let admitted = if original.every(relation, bound) {
                    Cow::Borrowed(original)
                } else {
                    Cow::Owned(original.keep_relation(relation, bound))
                };
                (axis, admitted)
            });
            if restricted.as_ref().is_some_and(|(_, axis)| axis.is_empty()) {
                continue;
            }
            observed.0 = true;
            if returned_axis == Some(self.old) {
                break;
            }
            let axis = |index| {
                restricted.as_ref().filter(|(slot, _)| index == *slot)
                    .map_or_else(|| row.get(index).map(Rc::as_ref), |(_, admitted)| Some(admitted.as_ref()))
            };
            let (old_min, old_max) = axis(self.old)?.extremes()?;
            let mismatch = match (value, returned_axis) {
                (IntegerReturn::Const(returned), None) => {
                    if returned != old_min { Some((returned, old_min)) }
                    else if returned != old_max { Some((returned, old_max)) }
                    else { None }
                }
                (IntegerReturn::Alias(_), Some(axis_index)) => {
                    let (returned_min, returned_max) = axis(axis_index)?.extremes()?;
                    if returned_min != old_max { Some((returned_min, old_max)) }
                    else if returned_max != old_min { Some((returned_max, old_min)) }
                    else { None }
                }
                _ => return None,
            };
            if let Some((returned, old)) = mismatch {
                let mut failure = SymbolicLiteralFailure::from_row(
                    slot, roots, row, returned_axis, Cow::Borrowed(returned), Some((self.old, old)),
                );
                if let Some((axis, admitted)) = &restricted {
                    if *axis != self.old && Some(*axis) != returned_axis {
                        failure.state.0[0][*axis] = Rc::new(IntegerSet::singleton(admitted.extremes()?.0));
                    }
                }
                observed.1 = Some(failure);
                break;
            }
        }
        Some(())
    }
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
struct NamedAuthoredReturn<'a> {
    block: BlockOrdinal,
    body: &'a super::ScalarBlock,
    value: &'a std::cell::OnceCell<Option<BigInt>>,
    branches: Option<&'a [std::cell::OnceCell<Option<BigInt>>; 2]>,
}

#[cfg(feature = "internal-checker")]
impl<'a> NamedAuthoredReturn<'a> {
    fn output(
        self, structure: &OccurrenceStructure, block: BlockOrdinal, slot: FinalOutputSlot,
    ) -> Option<&'a ScalarExpression> {
        if block != self.block || slot.output != 0 || structure.blocks.get(block.0)?.span != self.body.span
            || self.body.items.len().checked_sub(1)? != slot.item
        {
            return None;
        }
        let [output] = self.body.final_output_values.as_slice() else { return None; };
        if output.position != slot.output || output.span != slot.span
            || structure.edges.get(&(OccurrenceParent::Block(block), OccurrenceEdge::FinalOutput {
                item: slot.item, output: slot.output,
            })) != Some(&OccurrenceNode::Expression(slot.expression))
        {
            return None;
        }
        Some(&output.value)
    }

    fn checked_branch(
        self, structure: &OccurrenceStructure, block: BlockOrdinal, slot: FinalOutputSlot,
        index: usize, child: BlockOrdinal,
    ) -> Option<Self> {
        let value = self.branches?.get(index)?;
        let ScalarExpression::If { then_branch, else_branch, .. } = self.output(structure, block, slot)? else {
            return None;
        };
        let (edge, body) = if index == 0 {
            (OccurrenceEdge::ThenBranch, then_branch)
        } else {
            (OccurrenceEdge::ElseBranch, else_branch)
        };
        if structure.edges.get(&(OccurrenceParent::Expression(slot.expression), edge))
            != Some(&OccurrenceNode::Block(child))
            || structure.blocks.get(child.0)?.span != body.span
        {
            return None;
        }
        Some(Self { block: child, body, value, branches: None })
    }
}

#[cfg(feature = "internal-checker")]
impl<'a> ScopedAuthoredReturn<'a> for NamedAuthoredReturn<'a> {
    const ENABLED: bool = true;

    fn branch(
        self, structure: &OccurrenceStructure, block: BlockOrdinal, slot: FinalOutputSlot,
        index: usize, child: BlockOrdinal,
    ) -> Self {
        self.checked_branch(structure, block, slot, index, child).unwrap_or(self)
    }

    fn at(
        self, calls: &FunctionCallSites, block: BlockOrdinal, slot: FinalOutputSlot, ty: &ScalarType,
        roots: &IntegerRoots<'_>, path: &IntegerInputs,
    ) -> Option<&'a BigInt> {
        let structure = &calls.structure;
        let output = self.output(structure, block, slot)?;
        self.value.get_or_init(|| {
            if let ScalarExpression::Unary { operator: UnaryOperator::Negate, operand, .. } = output {
                if let ScalarExpression::Integer { value, .. } = operand.as_ref() {
                    let Some(OccurrenceNode::Expression(magnitude)) = structure.edges.get(&(
                        OccurrenceParent::Expression(slot.expression), OccurrenceEdge::UnaryOperand,
                    )) else { return None; };
                    if structure.checked_types.expressions.get(&slot.expression) != Some(ty)
                        || structure.folded_expressions.get(magnitude)
                            != Some(&super::control::FoldedOccurrence::SignedIntegerMagnitude)
                    {
                        return None;
                    }
                    #[cfg(test)]
                    AUTHORED_RETURN_CALCULATIONS.with(|count| count.set(count.get() + 1));
                    return Some(-value);
                }
            }
            let evaluate_closed = || {
                let (min, max) = super::typecheck::integer_bounds(ty)?;
                #[cfg(test)]
                AUTHORED_RETURN_CALCULATIONS.with(|count| count.set(count.get() + 1));
                nested_authored_integer_return(output, slot.expression, structure, ty, &min, &max, || Some(()))
            };
            let ScalarExpression::Binary { operator, left, right, .. } = output else {
                return is_authored_composite(output).then(evaluate_closed).flatten();
            };
            let operation = AuthoredIntegerOperation::checked(operator)?;
            if is_authored_composite(left) || is_authored_composite(right) {
                return evaluate_closed();
            }
            let parent = OccurrenceParent::Expression(slot.expression);
            let typed_operand = |edge| {
                let Some(OccurrenceNode::Expression(ordinal)) = structure.edges.get(&(parent, edge)) else { return None; };
                (structure.checked_types.expressions.get(ordinal) == Some(ty)).then_some(*ordinal)
            };
            if structure.checked_types.expressions.get(&slot.expression) != Some(ty) {
                return None;
            }
            let left_ordinal = typed_operand(OccurrenceEdge::BinaryLeft)?;
            let right_ordinal = typed_operand(OccurrenceEdge::BinaryRight)?;
            let formal_axis = |ordinal| {
                let Some(PlainNameIdentity::Lexical(binding)) = calls.prepared_plain_name(ordinal) else {
                    return None;
                };
                let (axis, axis_type) = roots.lookup(binding)?;
                (axis_type == ty && calls.boundary.checker_parameter_bindings.as_deref()?.get(axis) == Some(binding))
                    .then_some(axis)
            };
            let exact_formal = |ordinal, literal: &ScalarExpression| {
                if !matches!(literal, ScalarExpression::Integer { .. })
                    && !matches!(literal, ScalarExpression::Unary { operator: UnaryOperator::Negate, operand, .. }
                        if matches!(operand.as_ref(), ScalarExpression::Integer { .. }))
                {
                    return None;
                }
                path.singleton_at(formal_axis(ordinal)?).map(Cow::Borrowed)
            };
            let (left, right) = match (left.as_ref(), right.as_ref(), operator) {
                (ScalarExpression::Name { .. }, ScalarExpression::Name { .. }, BinaryOperator::Add | BinaryOperator::WrappingAdd | BinaryOperator::Subtract) => {
                    let left_axis = formal_axis(left_ordinal)?;
                    let right_axis = formal_axis(right_ordinal)?;
                    if left_axis == right_axis && !matches!(operator, BinaryOperator::WrappingAdd) {
                        if !matches!(operator, BinaryOperator::Subtract) {
                            return None;
                        }
                        #[cfg(test)]
                        AUTHORED_RETURN_CALCULATIONS.with(|count| count.set(count.get() + 1));
                        return Some(BigInt::from(0));
                    }
                    let (left, right) = path.singleton_pair_at(left_axis, right_axis)?;
                    (Cow::Borrowed(left), Cow::Borrowed(right))
                }
                (ScalarExpression::Name { .. }, literal, BinaryOperator::Add | BinaryOperator::WrappingAdd | BinaryOperator::Subtract) =>
                    (exact_formal(left_ordinal, literal)?, concrete_integer_literal(literal)?),
                (literal, ScalarExpression::Name { .. }, BinaryOperator::Add | BinaryOperator::WrappingAdd) => {
                    let value = exact_formal(right_ordinal, literal)?;
                    (concrete_integer_literal(literal)?, value)
                }
                (left, right, _) => (concrete_integer_literal(left)?, concrete_integer_literal(right)?),
            };
            let (min, max) = super::typecheck::integer_bounds(ty)?;
            let fits = |value: &BigInt| value >= &min && value <= &max;
            if !fits(&left) || !fits(&right) {
                return None;
            }
            #[cfg(all(test, feature = "internal-checker"))]
            AUTHORED_RETURN_CALCULATIONS.with(|count| count.set(count.get() + 1));
            let value = operation.apply(left, right, &min, &max)?;
            fits(&value).then_some(value)
        }).as_ref()
    }
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
enum AuthoredIntegerOperation {
    Add,
    WrappingAdd,
    Subtract,
    Multiply,
    Divide,
    Remainder,
}

#[cfg(feature = "internal-checker")]
impl AuthoredIntegerOperation {
    fn checked(operator: &BinaryOperator) -> Option<Self> {
        Some(match operator {
            BinaryOperator::Add => Self::Add,
            BinaryOperator::WrappingAdd => Self::WrappingAdd,
            BinaryOperator::Subtract => Self::Subtract,
            BinaryOperator::Multiply => Self::Multiply,
            BinaryOperator::Divide => Self::Divide,
            BinaryOperator::Remainder => Self::Remainder,
            _ => return None,
        })
    }

    fn apply(self, left: Cow<'_, BigInt>, right: Cow<'_, BigInt>, min: &BigInt, max: &BigInt) -> Option<BigInt> {
        Some(match (self, left, right) {
            (Self::Add, Cow::Owned(left), Cow::Owned(right)) => left + right,
            (Self::Add, Cow::Owned(left), right) => left + right.as_ref(),
            (Self::Add, left, Cow::Owned(right)) => right + left.as_ref(),
            (Self::Add, left, right) => left.as_ref() + right.as_ref(),
            (Self::WrappingAdd, left, right) =>
                super::typecheck::wrapping_integer_sum(left.as_ref(), right.as_ref(), min, max)?,
            (Self::Subtract, Cow::Owned(left), Cow::Owned(right)) => left - right,
            (Self::Subtract, Cow::Owned(left), right) => left - right.as_ref(),
            (Self::Subtract, left, Cow::Owned(right)) => left.as_ref() - right,
            (Self::Subtract, left, right) => left.as_ref() - right.as_ref(),
            (Self::Multiply, left, right) => left.as_ref() * right.as_ref(),
            (operation @ (Self::Divide | Self::Remainder), left, right) => {
                use num_bigint::Sign::{Minus, NoSign};
                let (left, right) = (left.as_ref(), right.as_ref());
                if right.sign() == NoSign || (right.sign() == Minus && right.bits() == 1 && left == min) {
                    return None;
                }
                match operation {
                    Self::Divide => left / right,
                    _ => left % right,
                }
            }
        })
    }
}

#[cfg(feature = "internal-checker")]
fn is_authored_composite(expression: &ScalarExpression) -> bool {
    match expression {
        ScalarExpression::Binary { .. } => true,
        ScalarExpression::Unary { operator: UnaryOperator::Negate, operand, .. } =>
            !matches!(operand.as_ref(), ScalarExpression::Integer { .. }),
        _ => false,
    }
}

#[cfg(feature = "internal-checker")]
pub(super) fn startup_checked_integer_constant<'a>(
    root: &'a ScalarExpression, ordinal: OccurrenceOrdinal, structure: &OccurrenceStructure, ty: &ScalarType,
    work: &mut usize,
) -> Option<Cow<'a, BigInt>> {
    if !is_authored_composite(root) {
        if structure.checked_types.expressions.get(&ordinal)? != ty { return None; }
        let value = concrete_integer_literal(root)?;
        return super::typecheck::integer_literal_fits_type(&value, ty).then_some(value);
    }
    let (min, max) = super::typecheck::integer_bounds(ty)?;
    nested_authored_integer_return(root, ordinal, structure, ty, &min, &max,
        || charge_call_work(work, 1)).map(Cow::Owned)
}

#[cfg(feature = "internal-checker")]
fn nested_authored_integer_return<'a>(
    root: &'a ScalarExpression, root_ordinal: OccurrenceOrdinal, structure: &OccurrenceStructure,
    ty: &ScalarType, min: &BigInt, max: &BigInt, mut admit_node: impl FnMut() -> Option<()>,
) -> Option<BigInt> {
    type Node<'a> = (&'a ScalarExpression, OccurrenceOrdinal);
    enum Frame<'a> {
        Left { right: Node<'a>, operation: AuthoredIntegerOperation },
        Right { left: Cow<'a, BigInt>, operation: AuthoredIntegerOperation },
        Negate,
    }
    let fits = |value: &BigInt| value >= min && value <= max;
    let mut stack = Vec::new();
    let mut next = (root, root_ordinal);
    loop {
        admit_node()?;
        let (expression, ordinal) = next;
        if structure.checked_types.expressions.get(&ordinal) != Some(ty) {
            return None;
        }
        let child = |edge| match structure.edges.get(&(OccurrenceParent::Expression(ordinal), edge)) {
            Some(OccurrenceNode::Expression(ordinal)) => Some(*ordinal),
            _ => None,
        };
        if let ScalarExpression::Binary { operator, left, right, .. } = expression {
            let operation = AuthoredIntegerOperation::checked(operator)?;
            stack.push(Frame::Left { right: (right, child(OccurrenceEdge::BinaryRight)?), operation });
            next = (left, child(OccurrenceEdge::BinaryLeft)?);
            continue;
        }
        if let ScalarExpression::Unary { operator: UnaryOperator::Negate, operand, .. } = expression {
            if !matches!(operand.as_ref(), ScalarExpression::Integer { .. }) {
                if min.sign() != num_bigint::Sign::Minus {
                    return None;
                }
                stack.push(Frame::Negate);
                next = (operand, child(OccurrenceEdge::UnaryOperand)?);
                continue;
            }
        }
        let mut value = concrete_integer_literal(expression)?;
        if !fits(&value) {
            return None;
        }
        loop {
            match stack.pop() {
                Some(Frame::Left { right, operation }) => {
                    stack.push(Frame::Right { left: value, operation });
                    next = right;
                    break;
                }
                Some(Frame::Right { left, operation }) => {
                    let computed = operation.apply(left, value, min, max)?;
                    if !fits(&computed) {
                        return None;
                    }
                    value = Cow::Owned(computed);
                }
                Some(Frame::Negate) => {
                    let computed = match value {
                        Cow::Borrowed(value) => -value,
                        Cow::Owned(value) => -value,
                    };
                    if !fits(&computed) {
                        return None;
                    }
                    value = Cow::Owned(computed);
                }
                None => return Some(value.into_owned()),
            }
        }
    }
}

#[cfg(all(test, feature = "internal-checker"))]
thread_local! {
    pub(super) static AUTHORED_RETURN_CALCULATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[derive(Debug, PartialEq, Eq)]
enum ProjectedEntry {
    Linked(usize),
    Detached(Rc<IntegerSet>),
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct IntegerAffineTransform {
    reflected: bool,
    offset: BigInt,
}

impl IntegerAffineTransform {
    #[cfg(feature = "internal-checker")]
    pub(super) fn unit(reflected: bool, offset: BigInt) -> Self {
        Self { reflected, offset }
    }

    pub(super) fn apply(&self, domain: &IntegerSet, inverse: bool) -> IntegerSet {
        domain.affine_unit(self.reflected, &self.offset, inverse)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn apply_point(&self, input: &BigInt) -> BigInt {
        if self.reflected { &self.offset - input } else { input + &self.offset }
    }

    #[cfg(feature = "internal-checker")]
    fn integral_reflection_fixed_point(&self) -> Option<BigInt> {
        (self.reflected && !self.offset.bit(0)).then(|| &self.offset >> 1usize)
    }

    #[cfg(feature = "internal-checker")]
    fn pull_back_cut(&self, relation: IntegerRelation, bound: &BigInt) -> (IntegerRelation, BigInt) {
        if self.reflected {
            (relation.reversed(), &self.offset - bound)
        } else {
            (relation, bound - &self.offset)
        }
    }

    #[cfg(feature = "internal-checker")]
    fn identity_everywhere(&self) -> bool {
        !self.reflected && self.offset.sign() == num_bigint::Sign::NoSign
    }

    fn inverse(&self) -> Self {
        Self { reflected: self.reflected, offset: if self.reflected { self.offset.clone() } else { -&self.offset } }
    }

    // self(inner(x))
    fn compose(&self, inner: &Self) -> Self {
        Self {
            reflected: self.reflected ^ inner.reflected,
            offset: if self.reflected { &self.offset - &inner.offset } else { &self.offset + &inner.offset },
        }
    }

    fn cancels(&self, inner: &Self) -> bool {
        if self.reflected != inner.reflected { return false; }
        if self.reflected { return self.offset == inner.offset; }
        use num_bigint::Sign::{Minus, NoSign, Plus};
        matches!((self.offset.sign(), inner.offset.sign()), (Minus, Plus) | (Plus, Minus) | (NoSign, NoSign))
            && self.offset.magnitude() == inner.offset.magnitude()
    }

    pub(super) fn fits(&self, domain: &IntegerSet, minimum: &BigInt, maximum: &BigInt) -> Option<()> {
        let (first, last) = domain.extremes()?;
        let (first, last) = if self.reflected {
            (&self.offset - last, &self.offset - first)
        } else {
            (first + &self.offset, last + &self.offset)
        };
        (first >= *minimum && last <= *maximum).then_some(())
    }
}

#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn signed_affine_reflection_has_only_its_integral_fixed_point() {
    for (offset, fixed) in [(-256, Some(-128)), (-255, None), (-2, Some(-1)), (-1, None),
        (0, Some(0)), (254, Some(127)), (255, None), (510, Some(255))]
    {
        let transform = IntegerAffineTransform { reflected: true, offset: BigInt::from(offset) };
        assert_eq!(transform.integral_reflection_fixed_point(), fixed.map(BigInt::from));
        if let Some(fixed) = fixed.map(BigInt::from) {
            assert_eq!(transform.apply_point(&fixed), fixed);
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct IntegerAffineAxes {
    anchor: usize,
    // Each member is ±anchor + offset; appended axes keep this sorted.
    members: Vec<(usize, Rc<IntegerAffineTransform>)>,
}

impl IntegerAffineAxes {
    fn member(&self, axis: usize) -> Option<&Rc<IntegerAffineTransform>> {
        let i = self.members.binary_search_by_key(&axis, |(member, _)| *member).ok()?;
        Some(&self.members[i].1)
    }

    fn contains(&self, axis: usize) -> bool {
        axis == self.anchor || self.member(axis).is_some()
    }

    fn between(&self, from: usize, to: usize) -> Option<Rc<IntegerAffineTransform>> {
        if from == to { return None; }
        if from == self.anchor { return self.member(to).cloned(); }
        let inverse = self.member(from)?.inverse();
        Some(Rc::new(if to == self.anchor { inverse } else { self.member(to)?.compose(&inverse) }))
    }
}

enum AffineAppend {
    Alias(usize),
    Member { anchor: usize, transform: Rc<IntegerAffineTransform> },
}

enum EqualOverwrite {
    Unchanged,
    RemoveAlias(usize),
    Promote { index: usize, axis: usize },
}

#[cfg(feature = "internal-checker")]
enum AffineOverwrite {
    Unchanged,
    Replace { old_anchor:usize, component:Option<Rc<IntegerAffineAxes>> },
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq, Eq)]
struct ClosedRadixAxes {
    input: usize,
    quotient: Option<usize>,
    remainder: Option<usize>,
    radix: BigInt,
    domain: Rc<IntegerSet>,
    normalized: Option<[Option<Rc<IntegerSet>>; 3]>,
}

#[cfg(feature = "internal-checker")]
pub(super) mod projected_f32;

#[cfg(feature = "internal-checker")]
mod storage_delta;
#[cfg(feature = "internal-checker")]
mod observed_integer;
#[cfg(feature = "internal-checker")]
pub(super) mod observed_f32_array;

#[cfg(feature = "internal-checker")]
use storage_delta::StorageDelta;
#[cfg(all(test, feature = "internal-checker"))]
thread_local! {
    static OBSERVED_U16_WRITES: std::cell::RefCell<Vec<(observed_f32_array::Cell,u16)>> = const { std::cell::RefCell::new(Vec::new()) };
}

#[cfg(all(test, feature = "internal-checker"))]
pub(super) fn take_observed_u16_writes() -> Vec<(observed_f32_array::Cell,u16)> {
    OBSERVED_U16_WRITES.with(|writes| std::mem::take(&mut *writes.borrow_mut()))
}

#[cfg(all(test, feature = "internal-checker"))]
pub(super) fn take_observed_storage_delta_visits() -> usize { storage_delta::take_path_visits() }


#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum NominalFieldIndices {
    None,
    One(u64),
    Many(Box<[u64]>),
}

#[cfg(feature = "internal-checker")]
impl NominalFieldIndices {
    pub(super) fn as_slice(&self) -> &[u64] {
        match self {
            Self::None => &[],
            Self::One(index) => std::slice::from_ref(index),
            Self::Many(indices) => indices,
        }
    }
}

#[cfg(feature = "internal-checker")]
impl From<Option<u64>> for NominalFieldIndices {
    fn from(index: Option<u64>) -> Self { index.map_or(Self::None,Self::One) }
}

#[cfg(feature = "internal-checker")]
impl From<Box<[u64]>> for NominalFieldIndices {
    fn from(indices: Box<[u64]>) -> Self {
        match indices.as_ref() { []=>Self::None, [index]=>Self::One(*index), _=>Self::Many(indices) }
    }
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct FloatFieldCell {
    pub(super) declaration: wosy_syntax::SourceSpan,
    pub(super) indices: NominalFieldIndices,
    pub(super) structure: super::ScalarStructId,
    pub(super) field: usize,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct ObservedNominalCell {
    pub(super) cell: observed_f32_array::Cell,
    pub(super) structure: super::ScalarStructId,
    pub(super) field: usize,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct ProjectedStorage {
    // Whole cells are immutable until a write on this symbolic path.
    // A canonical prepared declaration, not a spelling, identifies the allocation.
    scalars: Rc<HashMap<wosy_syntax::SourceSpan, (ScalarType, Rc<IntegerSet>)>>,
    fixed_arrays: Rc<HashMap<wosy_syntax::SourceSpan, (ScalarType, Rc<Vec<Rc<IntegerSet>>>)>>,
    arbitrary_flat_arrays: Rc<HashMap<wosy_syntax::SourceSpan,ScalarType>>,
    changes: StorageDelta<(wosy_syntax::SourceSpan, Option<usize>), Rc<IntegerSet>>,
    float_initial: Rc<HashMap<wosy_syntax::SourceSpan,super::checker_project::ObservedFloatAtom>>,
    float_changes: StorageDelta<wosy_syntax::SourceSpan,super::checker_project::ObservedFloatAtom>,
    enum_initial: Rc<HashMap<wosy_syntax::SourceSpan, (super::ScalarEnumId,u32)>>,
    aggregate_initial: Rc<HashSet<wosy_syntax::SourceSpan>>,
    field_updates: StorageDelta<FloatFieldCell, super::checker_project::ObservedFloatAtom>,
    integer_field_updates: StorageDelta<ObservedNominalCell, (ScalarType, i32)>,
    float_array_updates: StorageDelta<observed_f32_array::Cell, super::checker_project::ObservedFloatAtom>,
    f64_written_declarations: StorageDelta<wosy_syntax::SourceSpan, ()>,
    i32_array_updates: StorageDelta<observed_f32_array::Cell, i32>,
    u16_array_updates: StorageDelta<observed_f32_array::Cell, u16>,
    u8_array_updates: StorageDelta<observed_f32_array::Cell, u8>,
}

#[cfg(feature = "internal-checker")]
pub(super) struct ObservedFixedIntegerArray {
    element: ScalarType,
    values: Rc<Vec<Rc<IntegerSet>>>,
}

#[cfg(feature = "internal-checker")]
impl ObservedFixedIntegerArray {
    pub(super) fn read(&self, indices:&[u64], element:&ScalarType) -> Option<&BigInt> {
        let [index]=indices else {return None;};
        if element!=&self.element {return None;}
        self.values.get(usize::try_from(*index).ok()?)?.singleton_value()
    }
}

#[cfg(feature = "internal-checker")]
impl ProjectedStorage {
    pub(super) fn observed_integer_field(&self, cell: &ObservedNominalCell, ty: &ScalarType) -> Option<i32> {
        let (actual,value) = self.integer_field_updates.get(cell)?;
        (actual == ty).then_some(*value)
    }

    pub(super) fn overwrite_integer_field(&mut self, cell: ObservedNominalCell, ty: ScalarType, value: i32) -> Option<()> {
        if !self.has_observed_aggregate(&cell.cell.declaration) ||
            !matches!(ty, ScalarType::I32) && !(ty == ScalarType::U8 && u8::try_from(value).is_ok())
        { return None; }
        self.integer_field_updates.insert(cell,(ty,value));
        Some(())
    }

    pub(super) fn forget(&mut self) { *self = Self::default(); }

    pub(super) fn overwrite_scalar(&mut self, declaration: &wosy_syntax::SourceSpan, ty: &ScalarType, value: &BigInt) -> Option<()> {
        let (observed_type, _) = self.scalars.get(declaration)?;
        if observed_type != ty || if *ty == ScalarType::Bool {
            bool_result_lane(value).is_none()
        } else { !super::typecheck::integer_literal_fits_type(value,ty) } { return None; }
        self.changes.insert((declaration.clone(), None), Rc::new(IntegerSet::singleton(value)));
        Some(())
    }

    fn overwrite_array_element(&mut self, declaration: &wosy_syntax::SourceSpan, ty: &ScalarType, index: usize, value: &BigInt) -> Option<()> {
        let (array,extent)=if let Some((ty,cells))=self.fixed_arrays.get(declaration) {
            (ty,u64::try_from(cells.len()).ok()?)
        } else {
            let array=self.arbitrary_flat_arrays.get(declaration)?;
            let ScalarType::Array {length,..}=array else {return None;};
            (array,*length)
        };
        let ScalarType::Array {element,..}=array else {return None;};
        if element.as_ref() != ty || u64::try_from(index).ok()? >= extent
            || !super::typecheck::integer_literal_fits_type(value,ty) { return None; }
        self.changes.insert((declaration.clone(), Some(index)), Rc::new(IntegerSet::singleton(value)));
        Some(())
    }

    pub(super) fn settle(&mut self, mut touched: impl FnMut(&wosy_syntax::SourceSpan, Option<usize>, &BigInt) -> Option<()>) -> Option<()> {
        for ((declaration, index), value) in std::mem::take(&mut self.changes).into_entries() {
            touched(&declaration, index, value.singleton_value()?)?;
            if let Some(index) = index {
                let (_, array) = Rc::get_mut(&mut self.fixed_arrays)?.get_mut(&declaration)?;
                *Rc::get_mut(array)?.get_mut(index)? = value;
            } else {
                let (_, scalar) = Rc::get_mut(&mut self.scalars)?.get_mut(&declaration)?;
                *scalar = value;
            }
        }
        Some(())
    }

    pub(super) fn observed_u8_array_element(&self, cell:&observed_f32_array::Cell) -> Option<u8> {
        self.u8_array_updates.get(cell).copied()
    }

    pub(super) fn overwrite_u8_array_element(&mut self, cell:observed_f32_array::Cell, value:u8) -> Option<()> {
        if !self.has_observed_aggregate(&cell.declaration) { return None; }
        self.u8_array_updates.insert(cell,value);
        Some(())
    }

    pub(super) fn observed_u16_array_element(&self, cell:&observed_f32_array::Cell) -> Option<u16> {
        self.u16_array_updates.get(cell).copied()
    }

    pub(super) fn overwrite_u16_array_element(&mut self, cell:observed_f32_array::Cell, value:u16) -> Option<()> {
        if !self.has_observed_aggregate(&cell.declaration) { return None; }
        #[cfg(test)]
        OBSERVED_U16_WRITES.with(|writes| writes.borrow_mut().push((cell.clone(),value)));
        self.u16_array_updates.insert(cell,value);
        Some(())
    }

    pub(super) fn has_observed_flat_array(&self,declaration:&wosy_syntax::SourceSpan) -> bool {
        self.fixed_arrays.contains_key(declaration)||self.arbitrary_flat_arrays.contains_key(declaration)
    }

    pub(super) fn register_arbitrary_flat_integer(&mut self,declaration:wosy_syntax::SourceSpan,ty:&ScalarType) {
        if matches!(ty,ScalarType::Array {element,..} if is_integer_type(element)) {
            Rc::make_mut(&mut self.arbitrary_flat_arrays).insert(declaration,ty.clone());
        }
    }

    pub(super) fn known_fixed_integer_backing(
        &self, declaration:&wosy_syntax::SourceSpan, declared:&ScalarType,
    ) -> Option<ObservedFixedIntegerArray> {
        let (actual,values)=self.fixed_arrays.get(declaration)?;
        let ScalarType::Array {element,length,..}=actual else {return None;};
        if actual!=declared || u64::try_from(values.len()).ok()?!=*length {return None;}
        Some(ObservedFixedIntegerArray {element:element.as_ref().clone(),values:Rc::clone(values)})
    }

    pub(super) fn observed_flat_integer(&self,cell:&observed_f32_array::Cell,ty:&ScalarType) -> Option<&BigInt> {
        let [index]=cell.indices.as_ref() else { return None; };
        let index=usize::try_from(*index).ok()?;
        if let Some((ScalarType::Array {element,..},cells))=self.fixed_arrays.get(&cell.declaration) {
            if element.as_ref()!=ty {return None;}
            let known=cells.get(index)?;
            self.changes.get(&(cell.declaration.clone(),Some(index))).unwrap_or(known).singleton_value()
        } else {
            let ScalarType::Array {element,length,..}=self.arbitrary_flat_arrays.get(&cell.declaration)? else {return None;};
            if element.as_ref()!=ty || u64::try_from(index).ok()? >= *length {return None;}
            self.changes.get(&(cell.declaration.clone(),Some(index)))?.singleton_value()
        }
    }

    pub(super) fn overwrite_flat_integer(&mut self,cell:&observed_f32_array::Cell,ty:&ScalarType,value:&BigInt) -> Option<()> {
        let [index]=cell.indices.as_ref() else { return None; };
        self.overwrite_array_element(&cell.declaration,ty,usize::try_from(*index).ok()?,value)
    }

    #[cfg(test)]
    pub(super) fn observed_flat_i32(&self,cell:&observed_f32_array::Cell) -> Option<i32> {
        i32::try_from(self.observed_flat_integer(cell,&ScalarType::I32)?).ok()
    }

    pub(super) fn observed_i32_array_element(&self, cell: &observed_f32_array::Cell) -> Option<i32> {
        self.i32_array_updates.get(cell).copied()
    }

    pub(super) fn overwrite_i32_array_element(&mut self, cell: observed_f32_array::Cell, value: i32) -> Option<()> {
        if let [index]=cell.indices.as_ref() {
            return self.overwrite_array_element(&cell.declaration,&ScalarType::I32,usize::try_from(*index).ok()?,&value.into());
        }
        if !self.has_observed_aggregate(&cell.declaration) { return None; }
        self.i32_array_updates.insert(cell,value);
        Some(())
    }

    pub(super) fn observed_f32_array_element(&self, cell: &observed_f32_array::Cell) -> Option<projected_f32::ExactF32> {
        let super::checker_project::ObservedFloatAtom::Single(bits) = *self.float_array_updates.get(cell)? else { return None; };
        projected_f32::ExactF32::checked_bits(bits)
    }

    pub(super) fn observed_f64_array_element(&self, cell: &observed_f32_array::Cell) -> Option<u64> {
        let super::checker_project::ObservedFloatAtom::Double(bits) = *self.float_array_updates.get(cell)? else { return None; };
        Some(bits)
    }

    pub(super) fn f64_array_was_written(&self, declaration: &wosy_syntax::SourceSpan) -> bool {
        self.f64_written_declarations.get(declaration).is_some()
    }

    pub(super) fn overwrite_f64_array_element(&mut self, cell: observed_f32_array::Cell, bits: u64) -> Option<()> {
        if !self.has_observed_aggregate(&cell.declaration) || !f64::from_bits(bits).is_finite() { return None; }
        self.f64_written_declarations.insert(cell.declaration.clone(), ());
        self.float_array_updates.insert(cell, super::checker_project::ObservedFloatAtom::Double(bits));
        Some(())
    }

    pub(super) fn overwrite_f32_array_element(&mut self, cell: observed_f32_array::Cell, value: projected_f32::ExactF32) -> Option<()> {
        if !self.has_observed_aggregate(&cell.declaration) { return None; }
        self.float_array_updates.insert(cell,super::checker_project::ObservedFloatAtom::Single(value.0));
        Some(())
    }

    pub(super) fn observed_float_field(&self, cell: &FloatFieldCell) -> Option<super::checker_project::ObservedFloatAtom> {
        self.field_updates.get(cell).copied()
    }

    pub(super) fn observed_field(&self, cell: &FloatFieldCell) -> Option<projected_f32::ExactF32> {
        let super::checker_project::ObservedFloatAtom::Single(bits) = self.observed_float_field(cell)? else { return None; };
        projected_f32::ExactF32::checked_bits(bits)
    }

    pub(super) fn overwrite_float_field(&mut self, cell: FloatFieldCell,
        value: super::checker_project::ObservedFloatAtom) -> Option<()> {
        if !self.has_observed_aggregate(&cell.declaration) || !value.finite() { return None; }
        self.field_updates.insert(cell,value);
        Some(())
    }

    pub(super) fn overwrite_observed_field(&mut self, cell: FloatFieldCell, value: projected_f32::ExactF32) -> Option<()> {
        self.overwrite_float_field(cell,super::checker_project::ObservedFloatAtom::Single(value.0))
    }

    pub(super) fn observe_aggregate(&mut self, declaration: wosy_syntax::SourceSpan) {
        Rc::make_mut(&mut self.aggregate_initial).insert(declaration);
    }

    pub(super) fn has_observed_aggregate(&self, declaration: &wosy_syntax::SourceSpan) -> bool {
        self.aggregate_initial.contains(declaration)
    }

    pub(super) fn observe_float(&mut self, declaration: wosy_syntax::SourceSpan, value: super::checker_project::ObservedFloatAtom) {
        if value.finite() { Rc::make_mut(&mut self.float_initial).insert(declaration,value); }
    }

    #[cfg(test)]
    pub(super) fn observe_f32(&mut self, declaration: wosy_syntax::SourceSpan, bits: u32) {
        self.observe_float(declaration,super::checker_project::ObservedFloatAtom::Single(bits));
    }

    pub(super) fn overwrite_float(&mut self, declaration: wosy_syntax::SourceSpan,
        value: super::checker_project::ObservedFloatAtom) -> Option<()> {
        let initial = self.float_initial.get(&declaration)?;
        if !value.finite() || std::mem::discriminant(initial) != std::mem::discriminant(&value) { return None; }
        self.float_changes.insert(declaration,value);
        Some(())
    }

    pub(super) fn overwrite_f32_scalar(&mut self, declaration: wosy_syntax::SourceSpan,
        value: projected_f32::ExactF32) -> Option<()> {
        self.overwrite_float(declaration,super::checker_project::ObservedFloatAtom::Single(value.0))
    }

    pub(super) fn settle_float(&mut self,
        mut touched: impl FnMut(&wosy_syntax::SourceSpan, super::checker_project::ObservedFloatAtom) -> Option<()>,
    ) -> Option<()> {
        for (declaration,value) in std::mem::take(&mut self.float_changes).into_entries() {
            touched(&declaration,value)?;
            *Rc::make_mut(&mut self.float_initial).get_mut(&declaration)? = value;
        }
        Some(())
    }

    #[cfg(test)]
    pub(super) fn settle_f32(&mut self,
        mut touched: impl FnMut(&wosy_syntax::SourceSpan, projected_f32::ExactF32) -> Option<()>,
    ) -> Option<()> {
        self.settle_float(|declaration,value| {
            let super::checker_project::ObservedFloatAtom::Single(bits) = value else { return None; };
            touched(declaration,projected_f32::ExactF32::checked_bits(bits)?)
        })
    }

    pub(super) fn observe_enum(&mut self, declaration:wosy_syntax::SourceSpan, id:super::ScalarEnumId, tag:u32) {
        Rc::make_mut(&mut self.enum_initial).insert(declaration,(id,tag));
    }

    pub(super) fn observed_atom(&self, declaration: &wosy_syntax::SourceSpan) -> Option<super::checker_project::ObservedExactValue> {
        use super::checker_project::ObservedExactValue as Value;
        if let Some(value) = self.float_changes.get(declaration).or_else(|| self.float_initial.get(declaration)) {
            use super::checker_project::ObservedFloatAtom::{Single,Double};
            return Some(match *value {
                Single(bits) => Value::F32(projected_f32::ExactF32::checked_bits(bits)?),
                Double(bits) => Value::F64(bits),
            });
        }
        if let Some((id,tag)) = self.enum_initial.get(declaration) { return Some(Value::Enum(id.clone(),*tag)); }
        let (ty, base) = self.scalars.get(declaration)?;
        let value = self.changes.get(&(declaration.clone(), None)).unwrap_or(base).singleton_value()?;
        if *ty == ScalarType::Bool { return Some(Value::Boolean(bool_result_lane(value)? == 1)); }
        Some(Value::Integer(ty.clone(), value.clone()))
    }

    pub(super) fn observe_boolean(&mut self, declaration: wosy_syntax::SourceSpan, value: bool) {
        self.observe_scalar(declaration, &ScalarType::Bool, &BigInt::from(u8::from(value)));
    }

    // Independent entry has an initialized allocation of this type, not
    // the value present when the module initialized. It remains unreadable
    // to the exact interpreter until an authored write settles it.
    pub(super) fn register_arbitrary_integer(&mut self,declaration:wosy_syntax::SourceSpan,ty:&ScalarType)->Option<()> {
        let (low,high)=if *ty==ScalarType::Bool {(0u8.into(),1u8.into())}
            else {super::typecheck::integer_bounds(ty)?};
        Rc::make_mut(&mut self.scalars).insert(declaration,(ty.clone(),Rc::new(IntegerSet::closed_interval(low,high)?)));
        Some(())
    }

    pub(super) fn observe_scalar(&mut self, declaration: wosy_syntax::SourceSpan, ty: &ScalarType, value: &BigInt) {
        Rc::make_mut(&mut self.scalars).insert(declaration, (ty.clone(), Rc::new(IntegerSet::singleton(value))));
    }

    pub(super) fn observe_array<'v>(&mut self, declaration: wosy_syntax::SourceSpan, ty: &ScalarType, cells: impl ExactSizeIterator<Item = &'v BigInt>) {
        let ScalarType::Array { element, length, .. } = ty else { return; };
        if !is_integer_type(element) || u64::try_from(cells.len()).ok() != Some(*length) { return; }
        let cells = cells.map(|value| super::typecheck::integer_literal_fits_type(value, element)
            .then(|| Rc::new(IntegerSet::singleton(value)))).collect::<Option<Vec<_>>>();
        if let Some(cells) = cells { Rc::make_mut(&mut self.fixed_arrays).insert(declaration, (ty.clone(), Rc::new(cells))); }
    }
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Debug, PartialEq, Eq)]
enum RuntimeArrayExtent {
    Observed(Rc<IntegerSet>),
    // Assigned solely in an immutable local frame. This is the original
    // extent coordinate, not an independently equal-looking range.
    ImmutableAxis(usize),
    ImmutableAffine(usize, Rc<IntegerAffineTransform>),
}

#[cfg(feature = "internal-checker")]
impl RuntimeArrayExtent {
    fn values<'a>(&'a self,row: &'a IntegerRow) -> Option<Cow<'a, IntegerSet>> {
        match self {
            Self::Observed(values) => Some(Cow::Borrowed(values.as_ref())),
            Self::ImmutableAxis(axis) => row.get(*axis).map(|values| Cow::Borrowed(values.as_ref())),
            Self::ImmutableAffine(axis, transform) => Some(Cow::Owned(transform.apply(row.get(*axis)?,false))),
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct IntegerRow {
    cells: Vec<Rc<IntegerSet>>,
    equal_axes: Option<Rc<Vec<(usize, usize)>>>,
    affine: Option<Rc<Vec<Rc<IntegerAffineAxes>>>>,
    entry: Option<Rc<ProjectedEntry>>,
    projected_from: usize,
    #[cfg(feature = "internal-checker")]
    callable_history: usize,
    #[cfg(feature = "internal-checker")]
    storage: Option<Rc<ProjectedStorage>>,
    #[cfg(feature = "internal-checker")]
    observed_floats: Option<Rc<HashMap<ReferenceBindingId, projected_f32::ExactF32>>>,
    #[cfg(feature = "internal-checker")]
    observed_float_writes: StorageDelta<ReferenceBindingId, projected_f32::ExactF32>,
    #[cfg(feature = "internal-checker")]
    closed_radix: Option<Rc<Vec<ClosedRadixAxes>>>,
    #[cfg(feature = "internal-checker")]
    additive_forms: Option<Rc<std::collections::BTreeMap<usize, additive_rows::AdditiveForm>>>,
    #[cfg(feature = "internal-checker")]
    additive_sum_facts: Option<Rc<Vec<additive_rows::SumFact>>>,
    #[cfg(feature = "internal-checker")]
    additive_parameter_count: usize,
    #[cfg(feature = "internal-checker")]
    runtime_array_extents: Option<Rc<HashMap<ReferenceBindingId, RuntimeArrayExtent>>>,
    #[cfg(feature = "internal-checker")]
    order_facts: Option<Rc<Vec<difference_bounds::Arc>>>,
    #[cfg(feature = "internal-checker")]
    allow_wide_order: bool,
}

impl IntegerRow {
    fn new(cells: Vec<Rc<IntegerSet>>) -> Self { Self { cells,
        #[cfg(feature = "internal-checker")] order_facts: None,
        #[cfg(feature = "internal-checker")] allow_wide_order: false, equal_axes: None, affine: None, entry: None, projected_from: 0,
        #[cfg(feature = "internal-checker")]
        callable_history: 0,
        #[cfg(feature = "internal-checker")]
        storage: None,
        #[cfg(feature = "internal-checker")]
        observed_floats: None,
        #[cfg(feature = "internal-checker")]
        observed_float_writes: StorageDelta::default(),
        #[cfg(feature = "internal-checker")]
        closed_radix: None,
        #[cfg(feature = "internal-checker")]
        additive_forms: None,
        #[cfg(feature = "internal-checker")]
        additive_sum_facts: None,
        #[cfg(feature = "internal-checker")]
        additive_parameter_count: 0,
        #[cfg(feature = "internal-checker")]
        runtime_array_extents: None,
    } }

    #[cfg(feature = "internal-checker")]
    fn install_observed_float(&mut self, name: ReferenceBindingId, value: projected_f32::ExactF32) -> Option<()> {
        // A fresh execution of the same binding supersedes an earlier value.
        if self.observed_float_writes.get(&name).is_some() {
            self.observed_float_writes.insert(name, value);
        } else {
            Rc::make_mut(self.observed_floats.get_or_insert_with(Default::default)).insert(name, value);
        }
        Some(())
    }

    #[cfg(feature = "internal-checker")]
    fn read_observed_float(&self, name: &ReferenceBindingId) -> Option<projected_f32::ExactF32> {
        self.observed_float_writes.get(name).or_else(|| self.observed_floats.as_ref()?.get(name)).copied()
    }

    #[cfg(feature = "internal-checker")]
    fn replace_observed_float(&mut self, name: &ReferenceBindingId, value: projected_f32::ExactF32) -> Option<()> {
        // A resolved declaration alone is not evidence of a live value in this row.
        self.read_observed_float(name)?;
        self.observed_float_writes.insert(name.clone(), value);
        Some(())
    }

    fn has_projected_storage(&self) -> bool {
        #[cfg(feature = "internal-checker")]
        { self.storage.is_some() || self.runtime_array_extents.is_some() }
        #[cfg(not(feature = "internal-checker"))]
        { false }
    }

    fn equal_axes(&self) -> &[(usize, usize)] {
        self.equal_axes.as_deref().map_or(&[], Vec::as_slice)
    }

    fn canonical_axis(&self, axis: usize) -> usize {
        let equality = self.equal_axes();
        equality.binary_search_by_key(&axis, |(alias, _)| *alias).ok()
            .map_or(axis, |index| equality[index].1)
    }

    fn append_alias(&mut self, from: usize, domain: Rc<IntegerSet>) {
        let canonical = self.canonical_axis(from);
        let next = self.cells.len();
        Rc::make_mut(self.equal_axes.get_or_insert_with(|| Rc::new(Vec::new()))).push((next, canonical));
        self.cells.push(domain);
    }

    fn affine_classes(&self) -> impl Iterator<Item=&Rc<IntegerAffineAxes>> {
        self.affine.iter().flat_map(|classes| classes.iter())
    }

    // Coordinates in distinct components have distinct symbolic origins,
    // even when their type or current interval happens to be identical.
    fn affine_class(&self,axis:usize) -> Option<&Rc<IntegerAffineAxes>> {
        self.affine_classes().find(|class| class.contains(axis))
    }

    fn replace_affine_component(&mut self, old_anchor:usize, component:Option<Rc<IntegerAffineAxes>>) {
        if let Some(current)=&mut self.affine {
            let classes=Rc::make_mut(current);
            if let Some(at)=classes.iter().position(|class|class.anchor==old_anchor) {
                classes.remove(at);
            }
            if classes.is_empty() {self.affine=None;}
        }
        if let Some(component)=component {
            let classes=Rc::make_mut(self.affine.get_or_insert_with(||Rc::new(Vec::new())));
            let at=classes.partition_point(|class|class.anchor<component.anchor);
            classes.insert(at,component);
        }
    }

    fn prepare_affine(
        &self, from: usize, domain: &IntegerSet, transform: &Rc<IntegerAffineTransform>, work: &mut usize,
    ) -> Option<AffineAppend> {
        let from = self.canonical_axis(from);
        let components=self.affine.as_ref().map_or(0,|current|current.len());
        charge_call_work(work,components)?;
        let (anchor, count, inner) = match self.affine_class(from) {
            Some(class) if from != class.anchor =>
                (class.anchor, class.members.len(), Some(class.member(from)?)),
            Some(class) => (from, class.members.len(), None),
            None => (from, 0, None),
        };
        let identity = inner.map_or_else(
            || !transform.reflected && transform.offset.bits() == 0,
            |inner| transform.cancels(inner),
        );
        if identity {
            charge_call_work(work, self.equal_axes().len().saturating_add(1))?;
            return Some(AffineAppend::Alias(anchor));
        }
        // Charge mapped intervals, copy-on-write members, new member/domain
        // storage, and any composed transform before allocating the plan.
        let stored = if inner.is_some() { 4 } else { 3 };
        charge_call_work(work, domain.interval_count().saturating_add(count).saturating_add(stored))?;
        let transform = inner.map_or_else(|| Rc::clone(transform), |inner| Rc::new(transform.compose(inner)));
        Some(AffineAppend::Member { anchor, transform })
    }

    fn append_affine(&mut self, plan: AffineAppend) {
        match plan {
            AffineAppend::Alias(anchor) => self.append_alias(anchor, Rc::clone(&self.cells[anchor])),
            AffineAppend::Member { anchor, transform } => {
                let output = self.cells.len();
                let domain = Rc::new(transform.apply(&self.cells[anchor], false));
                let classes=Rc::make_mut(self.affine.get_or_insert_with(||Rc::new(Vec::new())));
                let at=classes.partition_point(|class| class.anchor<anchor);
                if classes.get(at).is_none_or(|class| class.anchor!=anchor) {
                    classes.insert(at,Rc::new(IntegerAffineAxes {anchor,members:Vec::new()}));
                }
                Rc::make_mut(&mut classes[at]).members.push((output, transform));
                self.cells.push(domain);
            }
        }
    }

    #[cfg(test)]
    fn test_append_affine(&mut self, from: usize, transform: Rc<IntegerAffineTransform>) -> Option<()> {
        let mut work = 0;
        let plan = self.prepare_affine(from, &self[from], &transform, &mut work)?;
        self.append_affine(plan);
        Some(())
    }

    fn affine_touches(&self, axis: usize) -> bool {
        self.affine_class(self.canonical_axis(axis)).is_some()
    }

    fn charge_affine_replacement(&self, axis: usize, intervals: usize, work: &mut usize) -> Option<()> {
        let axes = self.affine_class(self.canonical_axis(axis))
            .map_or(0, |class| class.members.len());
        if axes != 0 {
            *work = work.saturating_add(intervals.saturating_add(self.equal_axes().len()).saturating_mul(axes));
        }
        Some(())
    }

    fn replace_domain(&mut self, index: usize, set: Rc<IntegerSet>) {
        let canonical = self.canonical_axis(index);
        if let Some(class) = self.affine_class(canonical).cloned() {
            let anchor_domain = if let Some(transform) = class.member(canonical) {
                let anchor = Rc::new(transform.apply(&set, true));
                self.replace_equal_group(class.anchor, Rc::clone(&anchor));
                anchor
            } else {
                Rc::clone(&set)
            };
            for (member, transform) in &class.members {
                if *member != canonical {
                    self.replace_equal_group(*member, Rc::new(transform.apply(&anchor_domain, false)));
                }
            }
        }
        self.replace_equal_group(canonical, set);
    }

    fn has_joint_orders(&self) -> bool {
        #[cfg(feature = "internal-checker")]
        { self.symbolic_order() }
        #[cfg(not(feature = "internal-checker"))]
        { false }
    }

    fn has_closed_radix(&self) -> bool {
        #[cfg(feature = "internal-checker")]
        { self.closed_radix.is_some() }
        #[cfg(not(feature = "internal-checker"))]
        { false }
    }

    fn linked_axes(&self, first: usize, second: usize) -> bool {
        let first = self.canonical_axis(first);
        let second = self.canonical_axis(second);
        first == second || self.affine_class(first).is_some_and(|class| class.contains(second))
    }

    fn charge_affine_pair(&self, [first, second]: [usize; 2], [left, right]: [usize; 2], work: &mut usize) -> Option<()> {
        if self.affine.is_some() {
            self.charge_affine_replacement(first, left, work)?;
            if !self.linked_axes(first, second) {
                self.charge_affine_replacement(second, right, work)?;
            }
        }
        Some(())
    }

    #[cfg(feature = "internal-checker")]
    fn charge_link_lookup(&self, work: &mut usize) -> Option<()> {
        let depth = |count: usize| (usize::BITS - count.leading_zeros()) as usize;
        let aliases = depth(self.equal_axes().len());
        let affine = self.affine_classes().map(|class|1+depth(class.members.len())).sum::<usize>();
        charge_call_work(work, aliases.saturating_add(affine).saturating_mul(2))
    }

    // The pair receipt is anchored to this caller row. Reconstruct the first
    // restriction, then validate rather than overwrite the second if linked.
    #[cfg(feature = "internal-checker")]
    fn require_independent_named_pair(&self, work: &mut usize) -> Option<()> {
        self.charge_link_lookup(work)?;
        let left = self.canonical_axis(0);
        let right = self.canonical_axis(1);
        (self.entry.is_none() && left != right
            && !self.affine_class(left).is_some_and(|class|class.contains(right))).then_some(())
    }

    #[cfg(feature = "internal-checker")]
    fn require_named_pair_entry(&self, bool_axis: Option<usize>, work: &mut usize) -> Option<()> {
        self.require_independent_named_pair(work)?;
        if let Some(axis) = bool_axis {
            charge_call_work(work, 1)?;
            bool_result_lane(self.get(axis)?.singleton_value()?)?;
        }
        Some(())
    }

    fn replace_pair(&mut self, [first, second]: [usize; 2], [left, right]: [Rc<IntegerSet>; 2]) -> Option<()> {
        self.replace_domain(first, left);
        if self.linked_axes(first, second) {
            (self[second] == right).then_some(())
        } else {
            self.replace_domain(second, right);
            Some(())
        }
    }

    fn replace_equal_group(&mut self, canonical: usize, set: Rc<IntegerSet>) {
        if let Some(equality) = &self.equal_axes {
            for &(alias, root) in equality.iter() {
                if root == canonical {
                    self.cells[alias] = Rc::clone(&set);
                }
            }
        }
        self.cells[canonical] = set;
    }

    fn entry_domain(&self, formal: usize) -> &Rc<IntegerSet> {
        match self.entry.as_deref() {
            None => &self.cells[formal],
            Some(ProjectedEntry::Linked(axis)) => &self.cells[*axis],
            Some(ProjectedEntry::Detached(domain)) => domain,
        }
    }

    fn entry_alias(&self, formal: usize, axis: usize) -> bool {
        let canonical = self.canonical_axis(axis);
        match self.entry.as_deref() {
            None => canonical == formal,
            Some(ProjectedEntry::Linked(root)) => canonical == *root,
            Some(ProjectedEntry::Detached(_)) => false,
        }
    }

    fn entry_affine(&self, formal: usize, axis: usize) -> Option<Rc<IntegerAffineTransform>> {
        let from = match self.entry.as_deref() {
            None => formal,
            Some(ProjectedEntry::Linked(root)) => *root,
            Some(ProjectedEntry::Detached(_)) => return None,
        };
        self.affine_class(from)?.between(from, self.canonical_axis(axis))
    }

    fn entry_key(&self) -> Option<Result<usize, *const IntegerSet>> {
        self.entry.as_deref().map(|entry| match entry {
            ProjectedEntry::Linked(axis) => Ok(*axis),
            ProjectedEntry::Detached(domain) => Err(Rc::as_ptr(domain)),
        })
    }

    fn equal_overwrite(&self, axis: usize) -> EqualOverwrite {
        let Some(equality) = &self.equal_axes else { return EqualOverwrite::Unchanged; };
        if let Ok(index) = equality.binary_search_by_key(&axis, |(alias, _)| *alias) {
            EqualOverwrite::RemoveAlias(index)
        } else if let Some(index) = equality.iter().position(|&(_, root)| root == axis) {
            EqualOverwrite::Promote { index, axis: equality[index].0 }
        } else {
            EqualOverwrite::Unchanged
        }
    }

    fn tracks_overwrite(&self, axis: usize, preserve_entry: bool) -> bool {
        (preserve_entry && self.entry.is_none())
            || matches!(self.entry.as_deref(), Some(ProjectedEntry::Linked(root)) if *root == axis)
    }

    fn overwrite_prepared(&mut self, axis: usize, domain: Rc<IntegerSet>, preserve_entry: bool, equal: EqualOverwrite) {
        let replacement_root = match equal {
            EqualOverwrite::Unchanged => None,
            EqualOverwrite::RemoveAlias(index) => {
                let equality = Rc::make_mut(self.equal_axes.as_mut().expect("prepared alias"));
                equality.remove(index);
                if equality.is_empty() { self.equal_axes = None; }
                None
            }
            EqualOverwrite::Promote { index, axis: promoted } => {
                let equality = Rc::make_mut(self.equal_axes.as_mut().expect("prepared alias promotion"));
                equality.remove(index);
                for (_, root) in &mut equality[index..] {
                    if *root == axis { *root = promoted; }
                }
                if equality.is_empty() { self.equal_axes = None; }
                Some(promoted)
            }
        };
        #[cfg(feature = "internal-checker")]
        self.rewrite_orders_for_overwrite(axis,replacement_root);
        #[cfg(feature = "internal-checker")]
        self.rewrite_additive_for_overwrite(axis,replacement_root);

        if self.tracks_overwrite(axis, preserve_entry) {
            self.entry = Some(Rc::new(replacement_root.map_or_else(
                || ProjectedEntry::Detached(Rc::clone(&self.cells[axis])), ProjectedEntry::Linked)));
        }
        self.cells[axis] = domain;
    }

    fn overwrite(&mut self, axis: usize, domain: Rc<IntegerSet>, preserve_entry: bool) {
        self.overwrite_prepared(axis, domain, preserve_entry, self.equal_overwrite(axis));
    }

    #[cfg(feature = "internal-checker")]
    fn prepare_affine_overwrite(
        &self, axis: usize, preserve_entry: bool, work: &mut usize,
    ) -> Option<(EqualOverwrite, AffineOverwrite)> {
        let aliases = self.equal_axes().len();
        charge_call_work(work, aliases.saturating_add(1))?;
        let equal = self.equal_overwrite(axis);
        if !matches!(&equal, EqualOverwrite::Unchanged) {
            // Copy-on-write, removal and possible retargeting of the group.
            charge_call_work(work, aliases.saturating_mul(3))?;
        }
        let Some(class) = self.affine_class(axis) else {
            // A destination alias is not itself a class endpoint. Detaching it
            // leaves the pre-write class and its other aliases unchanged.
            return Some((equal, AffineOverwrite::Unchanged));
        };
        let promoted = match &equal {
            EqualOverwrite::Promote { axis, .. } => Some(*axis),
            _ => None,
        };
        if promoted.is_none() && self.tracks_overwrite(axis, preserve_entry) {
            // No distinct lexical snapshot denotes the old projected formal.
            // A detached marginal cannot prove correlation with surviving values.
            return None;
        }
        let survivors = class.members.len().checked_add(usize::from(promoted.is_some()))?;
        if survivors <= 1 {
            return Some((equal, AffineOverwrite::Replace {old_anchor:class.anchor,component:None}));
        }
        // Pay for the actual endpoint list, ordering, one inverse and at
        // most one composition per endpoint.
        let order_levels = usize::BITS - survivors.leading_zeros();
        charge_call_work(work, survivors.saturating_mul(4 + order_levels as usize).saturating_add(2))?;
        let mut ordered: Vec<_> = std::iter::once(class.anchor)
            .chain(class.members.iter().map(|(member, _)| *member))
            .filter_map(|old_axis| {
                if old_axis == axis {
                    promoted.map(|new_axis| (new_axis, old_axis))
                } else {
                    Some((old_axis, old_axis))
                }
            }).collect();
        ordered.sort_unstable_by_key(|&(new_axis, _)| new_axis);
        let ((anchor, old_anchor), members) = ordered.split_first()?;
        let inverse = if *old_anchor == class.anchor { None } else { Some(Rc::new(class.member(*old_anchor)?.inverse())) };
        let members = members.iter().map(|&(new_axis, old_axis)| {
            let transform = match &inverse {
                None => Rc::clone(class.member(old_axis)?),
                Some(inverse) if old_axis == class.anchor => Rc::clone(inverse),
                Some(inverse) => Rc::new(class.member(old_axis)?.compose(inverse)),
            };
            Some((new_axis, transform))
        }).collect::<Option<Vec<_>>>()?;
        Some((equal, AffineOverwrite::Replace {old_anchor:class.anchor,component:Some(Rc::new(IntegerAffineAxes { anchor: *anchor, members }))}))
    }

    #[cfg(feature = "internal-checker")]
    fn write_contextual_affine_value(
        &mut self, axis: usize, transform: IntegerAffineTransform,
        minimum: &BigInt, maximum: &BigInt, work: &mut usize,
    ) -> Option<()> {
        if self.write_checked_additive_context(axis,&transform,minimum,maximum,work)? { return Some(()); }
        let domain = self.get(axis)?;
        transform.fits(domain, minimum, maximum)?;
        if transform.identity_everywhere() { return Some(()); }
        charge_call_work(work, domain.interval_count())?;
        let image = Rc::new(transform.apply(domain, false));
        let (equal, affine) = self.prepare_affine_overwrite(axis, false, work)?;
        let old_canonical = self.canonical_axis(axis);

        // Take a real surviving preimage before detaching the assigned slot.
        let from = if image.singleton_value().is_some() { None }
            else if old_canonical != axis { Some((old_canonical, transform)) }
            else if let EqualOverwrite::Promote { axis: next, .. } = &equal {
                Some((*next, transform))
            } else if let Some(class) = self.affine_class(axis) {
                let survivor = std::iter::once(class.anchor).chain(class.members.iter().map(|&(i, _)| i))
                    .find(|&i| i != axis)?;
                Some((survivor, transform.compose(class.between(survivor, axis)?.as_ref())))
            } else { None };

        self.overwrite_prepared(axis, image, false, equal);
        if let AffineOverwrite::Replace {old_anchor,component} = affine { self.replace_affine_component(old_anchor,component); }
        let Some((origin, transform)) = from else { return Some(()); };
        if let Some(old) = self.affine_class(origin).cloned() {
            let mut replacement=old.clone();
            let for_anchor = if origin == old.anchor { transform } else { transform.compose(old.member(origin)?) };
            charge_call_work(work, old.members.len().saturating_add(1))?;
            let class = Rc::make_mut(&mut replacement);
            if axis < class.anchor {
                // Lexical truncation must not preserve a member after its
                // anchor: rebase if the reassigned slot is now the first.
                let inverse = Rc::new(for_anchor.inverse());
                for (_, current) in &mut class.members {
                    *current = Rc::new(current.compose(&inverse));
                }
                class.members.insert(0, (class.anchor, inverse));
                class.anchor = axis;
            } else {
                let at = class.members.partition_point(|&(member, _)| member < axis);
                class.members.insert(at, (axis, Rc::new(for_anchor)));
            }
            self.replace_affine_component(old.anchor,Some(replacement));
        } else {
            let (anchor, member, relation) = if origin < axis { (origin, axis, transform) }
                else { (axis, origin, transform.inverse()) };
            self.replace_affine_component(anchor,Some(Rc::new(IntegerAffineAxes { anchor, members: vec![(member, Rc::new(relation))] })));
        }
        Some(())
    }

    fn truncate(&mut self, depth: usize) {
        if let Some(ProjectedEntry::Linked(axis)) = self.entry.as_deref() {
            if *axis >= depth {
                self.entry = Some(Rc::new(ProjectedEntry::Detached(Rc::clone(&self.cells[*axis]))));
            }
        }
        if let Some(classes) = &mut self.affine {
            let classes=Rc::make_mut(classes);
            classes.retain_mut(|class| {
                let keep=class.members.partition_point(|(member,_)|*member<depth);
                if keep< class.members.len() && keep!=0 {Rc::make_mut(class).members.truncate(keep);}
                keep!=0
            });
            if classes.is_empty() {self.affine=None;}
        }
        #[cfg(feature = "internal-checker")]
        if let Some(extents) = &mut self.runtime_array_extents {
            let retired = |extent: &RuntimeArrayExtent|
                matches!(extent, RuntimeArrayExtent::ImmutableAxis(axis) | RuntimeArrayExtent::ImmutableAffine(axis, _) if *axis >= depth);
            if extents.values().any(retired) {
                Rc::make_mut(extents).retain(|_,extent| !retired(extent));
            }
        }
        #[cfg(feature = "internal-checker")]
        if let Some(edges)=&mut self.order_facts {
            if edges.iter().any(|edge|edge.left>=depth || edge.right>=depth) {
                Rc::make_mut(edges).retain(|edge|edge.left<depth && edge.right<depth);
                if edges.is_empty() {self.order_facts=None;}
            }
        }
        #[cfg(feature = "internal-checker")]
        if let Some(forms) = &mut self.additive_forms {
            if forms.last_key_value().is_some_and(|(&axis, _)| axis >= depth) {
                Rc::make_mut(forms).retain(|axis, _| *axis < depth);
                if forms.is_empty() { self.additive_forms = None; }
            }
        }
        #[cfg(feature = "internal-checker")]
        if let Some(facts) = &mut self.additive_sum_facts {
            // Only original independently typed entry axes participate in
            // these facts. Finishing the frame retires their whole relation.
            if facts.iter().any(|fact| fact.basis.iter().any(|&(axis, _)| axis >= depth)) {
                debug_assert!(facts.iter().all(|fact| fact.basis.iter().all(|&(axis, _)| axis >= depth)));
                self.additive_sum_facts = None;
            }
        }
        self.cells.truncate(depth);
        if let Some(equality) = &mut self.equal_axes {
            let keep = equality.partition_point(|(alias, _)| *alias < depth);
            if keep == 0 {
                self.equal_axes = None;
            } else if keep != equality.len() {
                Rc::make_mut(equality).truncate(keep);
            }
        }
    }
}

impl std::ops::Deref for IntegerRow {
    type Target = Vec<Rc<IntegerSet>>;
    fn deref(&self) -> &Self::Target { &self.cells }
}

impl std::ops::DerefMut for IntegerRow {
    fn deref_mut(&mut self) -> &mut Self::Target { &mut self.cells }
}

impl FromIterator<Rc<IntegerSet>> for IntegerRow {
    fn from_iter<T: IntoIterator<Item = Rc<IntegerSet>>>(iter: T) -> Self {
        Self::new(iter.into_iter().collect())
    }
}

#[derive(Default)]
struct IntegerRoots<'a> {
    #[cfg(feature = "internal-checker")]
    observed_float_field_read: Option<&'a dyn Fn(&ProjectedStorage, &FloatFieldCell) -> Option<projected_f32::ExactF32>>,
    #[cfg(feature = "internal-checker")]
    observed_float_call: Option<&'a ObservedFloatCall<'a>>,
    #[cfg(feature = "internal-checker")]
    observed_f32_array_read: Option<&'a observed_f32_array::Read<'a>>,
    #[cfg(feature = "internal-checker")]
    observed_scalar_getter: Option<&'a ObservedScalarGetter<'a>>,
    #[cfg(feature = "internal-checker")]
    observed_provider_call: Option<&'a ObservedProviderCall<'a>>,
    axes: Vec<(&'a ReferenceBindingId, &'a ScalarType)>,
    by_binding: HashMap<&'a ReferenceBindingId, usize>,
    parameters: usize,
    projected_entry_axis: Option<usize>,
    #[cfg(feature = "internal-checker")]
    grouped_entry_axes: Option<Vec<usize>>,
    #[cfg(feature = "internal-checker")]
    resumable_group_terminal: bool,
    unit_pair_work: Option<usize>,
    #[cfg(feature = "internal-checker")]
    symbolic_context_work: Option<usize>,
    #[cfg(feature = "internal-checker")]
    symbolic_context_entry_amount: bool,
    affine_work: Option<usize>,
    #[cfg(feature = "internal-checker")]
    named_pair_rectangles: bool,
    #[cfg(feature = "internal-checker")]
    independent_product: Option<Vec<Rc<IntegerSet>>>,
    #[cfg(feature = "internal-checker")]
    named_pair_bool_axis: Option<usize>,
    #[cfg(feature = "internal-checker")]
    named_exact_bool: bool,
    #[cfg(feature = "internal-checker")]
    allow_ordinary_integer_locals: bool,
    #[cfg(feature = "internal-checker")]
    allow_symbolic_history_locals: bool,
    #[cfg(feature = "internal-checker")]
    allow_projected_guard_calls: bool,
    #[cfg(feature = "internal-checker")]
    allow_ordinary_affine_overwrites: bool,
    #[cfg(feature = "internal-checker")]
    exact_returning_local_writes: bool,
    #[cfg(feature = "internal-checker")]
    exact_unary_contract_arithmetic: bool,
    #[cfg(feature = "internal-checker")]
    projected_narrow_integer: bool,
    #[cfg(feature = "internal-checker")]
    projected_history_prunes: Option<std::cell::RefCell<Vec<Rc<IntegerSet>>>>,
    #[cfg(feature = "internal-checker")]
    projected_scalar_local_write: bool,
    #[cfg(feature = "internal-checker")]
    parallel_value_arm: Option<BlockOrdinal>,
    #[cfg(feature = "internal-checker")]
    allow_ordinary_contextual_places: bool,
    #[cfg(feature = "internal-checker")]
    allow_exact_contextual_bool: bool,
    #[cfg(feature = "internal-checker")]
    allow_exact_contextual_counter_argument: bool,
    #[cfg(feature = "internal-checker")]
    allow_exact_contextual_resource_guard: bool,
    #[cfg(feature = "internal-checker")]
    allow_symbolic_contextual_bool: bool,
    #[cfg(feature = "internal-checker")]
    allow_real_integer_tail_call: bool,
    #[cfg(feature = "internal-checker")]
    allow_extended_scalar_locals: bool,
    #[cfg(feature = "internal-checker")]
    closed_float_guards: bool,
    #[cfg(feature = "internal-checker")]
    closed_additive_guards: bool,
    #[cfg(feature = "internal-checker")]
    imported_condition_arithmetic: bool,
    #[cfg(feature = "internal-checker")]
    mixed_guard_plan: Option<&'a MixedGuardPlan>,
    #[cfg(feature = "internal-checker")]
    allow_snapshot_history: bool,
    #[cfg(feature = "internal-checker")]
    ordinary_local_work: Option<usize>,
    #[cfg(feature = "internal-checker")]
    ordinary_comparison_work: Option<usize>,
    #[cfg(feature = "internal-checker")]
    startup_trace: Option<(&'a wosy_syntax::SourceIdentity, Rc<std::cell::RefCell<super::checker_project::failure_search::StartUpSearch>>)>,
    #[cfg(feature = "internal-checker")]
    callable_history: Option<&'a std::cell::RefCell<CallableHistories<'a>>>,
    #[cfg(feature = "internal-checker")]
    ready_history_call: Option<OccurrenceOrdinal>,
    #[cfg(feature = "internal-checker")]
    ready_callback_argument_offset: usize,
    #[cfg(feature = "internal-checker")]
    ready_unit_arguments: std::collections::VecDeque<(usize, ComputedUnitOperands)>,
    reached_obligation: bool,
    proof_reflexive_branches: bool,
    #[cfg(feature = "internal-checker")]
    checked_read_resume: Option<CheckedReadResume>,
    #[cfg(feature = "internal-checker")]
    linked_checked_reads: bool,
    #[cfg(feature = "internal-checker")]
    linked_access_body: bool,
}

impl<'a> IntegerRoots<'a> {
    fn park_history_call(&mut self, site: OccurrenceOrdinal) -> bool {
        #[cfg(feature = "internal-checker")]
        if self.callable_history.is_some_and(|tracker| tracker.borrow().shared) {
            if self.ready_history_call == Some(site) { self.ready_history_call = None; }
            else { return true; }
        }
        let _ = site;
        false
    }

    #[cfg(feature = "internal-checker")]
    fn after_startup_candidate(&self) -> Option<()> {
        if self.startup_trace.as_ref().is_some_and(|(_, trace)| trace.borrow().cannot_continue())
            || self.callable_history.is_some_and(|trace| trace.borrow().stopped) {
            None
        } else { Some(()) }
    }

    fn add(&mut self, binding: &'a ReferenceBindingId, ty: &'a ScalarType) {
        let previous = self.by_binding.insert(binding, self.axes.len());
        assert!(previous.is_none());
        self.axes.push((binding, ty));
    }

    fn lookup(&self, binding: &ReferenceBindingId) -> Option<(usize, &'a ScalarType)> {
        let index = *self.by_binding.get(binding)?;
        Some((index, self.axes[index].1))
    }

    #[cfg(feature = "internal-checker")]
    fn prepare_original_parameter_places(&mut self,calls:&'a FunctionCallSites,entry:&mut IntegerInputs)->Option<()> {
        // Keep the original argument coordinates at the frame boundary.
        // Assignment to a formal is a write to its current lexical place,
        // not a new value for the original variables of an earlier sum.
        let written=calls.assignments.keys().filter_map(|&(block,item)|
            checked_scalar_assignment(calls,super::control::BlockPosition{block,item})
                .map(|(binding,_,_,_)|binding)).collect::<HashSet<_>>();
        let shadowed=self.axes[..self.parameters].iter().copied().enumerate()
            .filter(|(_, (binding,_))|written.contains(binding)).collect::<Vec<_>>();
        for (original,(binding,ty)) in shadowed {
            entry.append_ordinary_copy(original,self)?;
            if self.by_binding.insert(binding,self.axes.len())!=Some(original) {return None;}
            self.axes.push((binding,ty));
        }
        Some(())
    }

    fn truncate(&mut self, depth: usize) {
        for (binding, _) in self.axes.drain(depth..) {
            self.by_binding.remove(binding);
        }
    }
}

#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct IntegerInputs(Vec<IntegerRow>);

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
enum SnapshotIndexValue {
    Literal(usize),
    Axis(usize),
}

impl IntegerInputs {
    #[cfg(feature = "internal-checker")]
    fn append_ordinary_copy(&mut self, axis: usize, roots: &mut IntegerRoots<'_>) -> Option<()> {
        for row in &self.0 {
            let work = if row.affine.is_some() {
                roots.affine_work.as_mut()?
            } else {
                roots.ordinary_local_work.get_or_insert(0)
            };
            charge_call_work(work, row.equal_axes().len().saturating_add(2))?;
        }
        for row in &mut self.0 {
            row.append_alias(axis, Rc::clone(&row[axis]));
        }
        Some(())
    }

    #[cfg(feature = "internal-checker")]
    fn bounded_snapshot_path(
        self, root: &super::checker_directive::CheckerSnapshotNode,
        steps: &[(usize, SnapshotIndexValue)], mut field_axis: impl FnMut(usize) -> Option<usize>,
        work: &mut usize,
    ) -> Option<Self> {
        use super::checker_directive::CheckerSnapshotNode as Node;
        if steps.is_empty() { return None; }
        let mut axes = HashMap::new();
        let mut axis_at = |leaf: usize| {
            Some(match axes.entry(leaf) {
                std::collections::hash_map::Entry::Occupied(slot) => *slot.get(),
                std::collections::hash_map::Entry::Vacant(slot) => *slot.insert(field_axis(leaf)?),
            })
        };
        type Indices = std::iter::Peekable<std::iter::Flatten<std::vec::IntoIter<std::ops::RangeInclusive<usize>>>>;
        enum Frame<'a> {
            Read(IntegerRow, &'a Node, &'a [(usize, SnapshotIndexValue)]),
            Split(IntegerRow, &'a [Node], &'a [(usize, SnapshotIndexValue)], usize, Indices),
        }
        let mut result = Vec::new();
        let mut pending = Vec::new();
        for input in self.0 {
            pending.push(Frame::Read(input, root, steps));
            while let Some(step) = pending.pop() {
                charge_call_work(work, 1)?;
                match step {
                    Frame::Read(mut row, node, remaining) => {
                        let Some((&(length, index), rest)) = remaining.split_first() else {
                            let Node::Leaf(leaf) = node else { return None; };
                            let growth = if row.len() == row.cells.capacity() { row.len() } else { 0 };
                            charge_call_work(work, row.equal_axes().len().saturating_add(growth).saturating_add(2))?;
                            let field = axis_at(*leaf)?;
                            row.append_alias(field, row.get(field)?.clone());
                            result.push(row);
                            continue;
                        };
                        let Node::Array(children) = node else { return None; };
                        if length == 0 || length != children.len() { return None; }
                        let axis = match index {
                            SnapshotIndexValue::Literal(index) => {
                                pending.push(Frame::Read(row, children.get(index)?, rest));
                                continue;
                            }
                            SnapshotIndexValue::Axis(axis) => axis,
                        };
                        let indices = row.get(axis)?;
                        let (lower, upper) = indices.extremes()?;
                        let first = usize::try_from(lower).ok()?;
                        let last = usize::try_from(upper).ok()?;
                        // Preserve the original legal-index predicate; don't
                        // intersect away an out-of-bounds runtime coordinate.
                        if last >= length || first > last { return None; }
                        if first == last {
                            pending.push(Frame::Read(row, children.get(first)?, rest));
                            continue;
                        }
                        charge_call_work(work, indices.interval_count())?;
                        let ranges = indices.intervals().map(|(lower, upper)|
                            Some(usize::try_from(lower).ok()?..=usize::try_from(upper).ok()?))
                            .collect::<Option<Vec<_>>>()?;
                        pending.push(Frame::Split(row, children, rest, axis, ranges.into_iter().flatten().peekable()));
                    }
                    Frame::Split(row, children, rest, axis, mut indices) => {
                        let index = indices.next()?;
                        let mut next = if indices.peek().is_some() {
                            let cost = row.len().saturating_mul(2).saturating_add(row.equal_axes().len());
                            charge_call_work(work, cost)?;
                            let next = row.clone();
                            pending.push(Frame::Split(row, children, rest, axis, indices));
                            next
                        } else { row };
                        let mut cost = 5;
                        next.charge_affine_replacement(axis, 1, &mut cost)?;
                        charge_call_work(work, cost)?;
                        next.replace_domain(axis, Rc::new(IntegerSet::singleton(&BigInt::from(index))));
                        pending.push(Frame::Read(next, children.get(index)?, rest));
                    }
                }
            }
        }
        Some(Self(result))
    }

    // Only visited from actual copy/relational transfer sites, never from the
    // generic drive loop. Affine rows are already metered by that lane.
    #[cfg(feature = "internal-checker")]
    fn charge_local_alias_work(&self, work: &mut Option<usize>, passes: usize) -> Option<()> {
        if let Some(work) = work {
            for row in &self.0 {
                charge_call_work(work, 1)?;
                if row.affine.is_none() && row.equal_axes.is_some() {
                    charge_call_work(work, row.equal_axes().len().saturating_mul(passes))?;
                }
            }
        }
        Some(())
    }

    #[cfg(any(test, feature = "internal-checker"))]
    fn from_cells(rows: Vec<Vec<Rc<IntegerSet>>>) -> Self {
        Self(rows.into_iter().map(IntegerRow::new).collect())
    }

    #[cfg(feature = "internal-checker")]
    fn charge_projected_integer_directive(&self, roots: &mut IntegerRoots<'_>, predicate: &CheckerPredicate) -> Option<()> {
        let axis = match predicate {
            CheckerPredicate::Integer(predicate) => Some(roots.lookup(&predicate.binding)?.0),
            CheckerPredicate::Boolean(_) => None,
            _ => return None,
        };
        let work = roots.ordinary_local_work.get_or_insert(0);
        for row in &self.0 {
            // Both directive outcomes may own a row; charge columns, equality
            // copies, and the full interval walk before partitioning.
            let cost = 1usize.saturating_add(row.len().saturating_mul(2))
                .saturating_add(row.equal_axes().len().saturating_mul(2))
                .saturating_add(axis.map_or(0, |axis| row[axis].interval_count()).saturating_mul(2));
            charge_call_work(work, cost)?;
        }
        Some(())
    }

    fn axis_has_alias(&self, axis: usize) -> bool {
        self.0.iter().any(|row| {
            let canonical = row.canonical_axis(axis);
            row.equal_axes().iter().any(|(_, root)| *root == canonical)
        })
    }

    #[cfg(feature = "internal-checker")]
    fn axis_has_visible_alias(&self, axis: usize, roots: &mut IntegerRoots<'_>) -> Option<bool> {
        let work = roots.ordinary_local_work.get_or_insert(0);
        for row in &self.0 {
            charge_call_work(work, row.equal_axes().len().saturating_add(1))?;
            let canonical = row.canonical_axis(axis);
            if row.equal_axes().iter().any(|&(alias, root)| root == canonical
                && !matches!(roots.axes[alias].0.kind, super::ReferenceBindingKind::CheckerSnapshotField(_)))
            {
                return Some(true);
            }
        }
        Some(false)
    }

    fn common_equal_axes(&self) -> Vec<(usize, usize)> {
        let Some((first, rest)) = self.0.split_first() else { return Vec::new(); };
        first.equal_axes().iter().copied().filter(|&(axis, canonical)|
            rest.iter().all(|row| row.canonical_axis(axis) == row.canonical_axis(canonical))
        ).collect()
    }

    #[cfg(feature = "internal-checker")]
    fn common_equal_axes_bounded(&self, work: &mut usize) -> Option<Vec<(usize, usize)>> {
        let Some((first, rest)) = self.0.split_first() else { return Some(Vec::new()); };
        let Some(aliases) = &first.equal_axes else { return Some(Vec::new()); };
        charge_call_work(work, aliases.len().saturating_add(1))?;
        let mut common = aliases.as_ref().clone();
        for row in rest {
            if common.is_empty() { break; }
            charge_call_work(work, 1)?;
            let Some(other) = &row.equal_axes else { common.clear(); break; };
            if Rc::ptr_eq(aliases, other) { continue; }
            let lookups = usize::BITS - other.len().leading_zeros();
            charge_call_work(work, common.len().saturating_mul(1 + 2 * lookups as usize))?;
            common.retain(|&(axis, canonical)| row.canonical_axis(axis) == row.canonical_axis(canonical));
        }
        Some(common)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn row_equal_axes(&self, row: usize) -> Option<&[(usize, usize)]> {
        Some(self.0.get(row)?.equal_axes())
    }

    pub(super) fn closed() -> Self {
        Self(vec![IntegerRow::default()])
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn entry_point(coordinates: &[BigInt]) -> Self {
        Self(vec![coordinates.iter().map(|value| Rc::new(IntegerSet::singleton(value))).collect()])
    }

    fn singleton_at(&self, axis: usize) -> Option<&BigInt> {
        self.singleton_axis(axis).map(|(value, _)| value)
    }

    fn singleton_axis(&self, axis: usize) -> Option<(&BigInt, &Rc<IntegerSet>)> {
        self.singleton_axis_with(axis, || Some(()))
    }

    fn singleton_axis_with(
        &self, axis: usize, mut inspect: impl FnMut() -> Option<()>,
    ) -> Option<(&BigInt, &Rc<IntegerSet>)> {
        let (first, rest) = self.0.split_first()?;
        inspect()?;
        let domain = &first[axis];
        let value = domain.singleton_value()?;
        rest.iter().all(|row| inspect().is_some() && row[axis].singleton_value() == Some(value))
            .then_some((value, domain))
    }

    #[cfg(feature = "internal-checker")]
    fn singleton_pair_at(&self, left: usize, right: usize) -> Option<(&BigInt, &BigInt)> {
        let (first, rest) = self.0.split_first()?;
        let left_value = first[left].singleton_value()?;
        let right_value = first[right].singleton_value()?;
        rest.iter().all(|row| {
            row[left].singleton_value() == Some(left_value) && row[right].singleton_value() == Some(right_value)
        }).then_some((left_value, right_value))
    }

    fn project_axis(&self, axis: usize) -> Option<Rc<IntegerSet>> {
        self.project_domain(|row| &row[axis])
    }

    pub(super) fn project_axis_bounded(&self, axis: usize, work: &mut usize) -> Option<Rc<IntegerSet>> {
        let (first, rest) = self.0.split_first()?;
        let first = &first[axis];
        charge_call_work(work, 1)?;
        let mut remaining = rest.iter().map(|row| &row[axis]);
        while let Some(domain) = remaining.next() {
            charge_call_work(work, 1)?;
            if Rc::ptr_eq(first, domain) { continue; }

            // Only allocate the distinct-set table once the shared-domain fast
            // path fails. Prefix rows all point to `first`; don't rescan them.
            let mut seen = std::collections::HashSet::new();
            let mut unique = Vec::new();
            let mut intervals = 0usize;
            for domain in [first, domain].into_iter().chain(remaining) {
                charge_call_work(work, 1)?;
                if seen.insert(Rc::as_ptr(domain)) {
                    let count = domain.interval_count();
                    charge_call_work(work, count)?;
                    intervals = intervals.checked_add(count)?;
                    unique.push(domain.as_ref());
                }
            }
            // IntegerSet::union gathers, sorts and normalizes intervals.
            let levels = usize::BITS - intervals.leading_zeros();
            charge_call_work(work, intervals.saturating_mul(1 + levels as usize))?;
            return Some(Rc::new(IntegerSet::union(unique)));
        }
        Some(Rc::clone(first))
    }

    fn project_entry(&self, formal: usize) -> Option<Rc<IntegerSet>> {
        self.project_domain(|row| row.entry_domain(formal))
    }

    fn project_domain(&self, domain: impl Fn(&IntegerRow) -> &Rc<IntegerSet>) -> Option<Rc<IntegerSet>> {
        let (first, rest) = self.0.split_first()?;
        let first = domain(first);
        Some(if rest.iter().all(|row| Rc::ptr_eq(first, domain(row))) {
            Rc::clone(first)
        } else {
            Rc::new(IntegerSet::union(self.0.iter().map(|row| domain(row).as_ref())))
        })
    }

    fn restrict_axis(&mut self, axis: usize, survivors: &IntegerSet) {
        self.0.retain_mut(|row| match row[axis].intersection(survivors) {
            IntegerIntersection::Unchanged => true,
            IntegerIntersection::Empty => false,
            IntegerIntersection::Changed(retained) => {
                row.replace_domain(axis, Rc::new(retained));
                true
            }
        });
    }

    fn charge_affine_disjunction(
        &self, axis: usize, cuts: &IntegerCutUnion<'_>, require: bool, work: &mut usize,
    ) -> Option<()> {
        let uniform = cuts.uniform();
        let extra = cuts.max_added_intervals().saturating_sub(1);
        let copies = require && uniform != Some(true);
        if extra == 0 && !copies {
            return Some(());
        }
        for row in &self.0 {
            if row.affine.is_none() {
                continue;
            }
            if copies {
                *work = work.saturating_add(row.len());
            }
            if extra != 0 && row.affine_touches(axis) {
                *work = work.saturating_add(extra.saturating_mul(4).saturating_mul(row.affine_class(row.canonical_axis(axis))?.members.len()));
            }
        }
        Some(())
    }

    fn disjunction_failure_witness(&self, axis: usize, cuts: &IntegerCutUnion<'_>) -> Self {
        if let Some(passes) = cuts.uniform() {
            return if passes { Self::default() } else { Self(self.0.clone()) };
        }
        let mut witness = Self::default();
        for row in &self.0 {
            match row[axis].filter_by(cuts, false) {
                IntegerIntersection::Empty => {}
                IntegerIntersection::Unchanged => witness.0.push(row.clone()),
                IntegerIntersection::Changed(intersection) => {
                    let mut row = row.clone();
                    row.replace_domain(axis, Rc::new(intersection));
                    witness.0.push(row);
                }
            }
        }
        witness
    }

    fn narrow_disjunction_or_witness(&mut self, axis: usize, cuts: &IntegerCutUnion<'_>) -> Self {
        if let Some(passes) = cuts.uniform() {
            return if passes { Self::default() } else { std::mem::take(self) };
        }
        let mut rejected_prefix = 0;
        let mut surviving = false;
        self.0.retain_mut(|row| match row[axis].filter_by(cuts, true) {
            IntegerIntersection::Empty if !surviving => {
                rejected_prefix += 1;
                true
            }
            IntegerIntersection::Empty => false,
            IntegerIntersection::Unchanged => {
                surviving = true;
                true
            }
            IntegerIntersection::Changed(intersection) => {
                surviving = true;
                row.replace_domain(axis, Rc::new(intersection));
                true
            }
        });
        if !surviving {
            return std::mem::take(self);
        }
        drop(self.0.drain(..rejected_prefix));
        Self::default()
    }

    fn split(
        self,
        roots: &IntegerRoots<'_>,
        predicate: &CheckerPredicate,
    ) -> Option<(Self, Self, Option<usize>)> {
        let predicate = match predicate {
            CheckerPredicate::Boolean(true) => return Some((self, Self::default(), None)),
            CheckerPredicate::Boolean(false) => return Some((Self::default(), self, None)),
            CheckerPredicate::ProofReflexiveBranch(value) if roots.proof_reflexive_branches => {
                return Some(if *value { (self, Self::default(), None) } else { (Self::default(), self, None) });
            }
            CheckerPredicate::Integer(predicate) => predicate,
            CheckerPredicate::NamedBoolEntry { .. } | CheckerPredicate::EntryDomain { .. }
            | CheckerPredicate::DirectiveDisjunction { .. } | CheckerPredicate::ProofReflexiveBranch(_) | CheckerPredicate::ProofEntryRelation { .. } => return None,
        };
        let (index, ty) = roots.lookup(&predicate.binding)?;
        if ty != &predicate.ty {
            return None;
        }
        #[cfg(feature = "internal-checker")]
        if self.0.iter().any(IntegerRow::has_additive_forms) {
            let relation = IntegerRelation::from_operator(&predicate.operator)?;
            let [failing, passing] = self.ordinary_atom(
                OrdinaryIntegerAtom::Literal(index, relation, &predicate.bound), [true, true], &mut 0,
            )?;
            return Some((passing, failing, None));
        }
        let (passing, failing) = self.split_equal_axis(index, &predicate.operator, &predicate.bound)?;
        Some((passing, failing, Some(index)))
    }

    #[cfg(feature = "internal-checker")]
    fn split_axis(self, index: usize, operator: &BinaryOperator, bound: &BigInt) -> Option<(Self, Self)> {
        self.split_equal_axis(index, operator, bound)
    }

    fn split_equal_axis(self, index: usize, operator: &BinaryOperator, bound: &BigInt) -> Option<(Self, Self)> {
        self.split_coordinate(index, |values| values.split(operator, bound))
    }

    fn split_coordinate(self, index: usize, mut split: impl FnMut(&IntegerSet) -> Option<(IntegerSet, IntegerSet)>) -> Option<(Self, Self)> {
        let mut passing = Self::default();
        let mut failing = Self::default();
        for mut row in self.0 {
            let (yes, no) = split(row.get(index)?)?;
            if yes.is_empty() {
                failing.0.push(row);
            } else if no.is_empty() {
                passing.0.push(row);
            } else {
                let mut alternate = row.clone();
                row.replace_domain(index, Rc::new(yes));
                alternate.replace_domain(index, Rc::new(no));
                #[cfg(feature = "internal-checker")]
                if row.symbolic_order() {
                    let mut work=0;
                    passing.0.extend(row.normalize_orders(&[],&mut work)?.0);
                    failing.0.extend(alternate.normalize_orders(&[],&mut work)?.0);
                    continue;
                }
                passing.0.push(row);
                failing.0.push(alternate);
            }
        }
        Some((passing, failing))
    }

    #[cfg(feature = "internal-checker")]
    fn split_partition(mut self, index: usize, accepted: &IntegerCutUnion<'_>) -> (Self, Self) {
        use super::symbolic_integer::IntegerSetPartition;
        match accepted.uniform() {
            Some(true) => return (self, Self::default()),
            Some(false) => return (Self::default(), self),
            None => {}
        }
        let mut retained_side = None;
        let mut other = Self::default();
        self.0.retain_mut(|row| {
            let passing = match row[index].partition_by(accepted) {
                IntegerSetPartition::True => true,
                IntegerSetPartition::False => false,
                IntegerSetPartition::Mixed(yes, no) => {
                    let (retained, moved) = if *retained_side.get_or_insert(true) { (yes, no) } else { (no, yes) };
                    let mut alternate = row.clone();
                    row.replace_domain(index, Rc::new(retained));
                    alternate.replace_domain(index, Rc::new(moved));
                    other.0.push(alternate);
                    return true;
                }
            };
            if passing == *retained_side.get_or_insert(passing) {
                true
            } else {
                other.0.push(std::mem::take(row));
                false
            }
        });
        if retained_side == Some(false) { (other, self) } else { (self, other) }
    }

    fn failing_witness(&self, roots: &IntegerRoots<'_>, predicate: &CheckerPredicate) -> Option<Self> {
        let predicate = match predicate {
            CheckerPredicate::Boolean(true) => return Some(Self::default()),
            CheckerPredicate::Boolean(false) => return Some(Self(self.0.clone())),
            CheckerPredicate::Integer(predicate) => predicate,
            CheckerPredicate::NamedBoolEntry { .. } | CheckerPredicate::EntryDomain { .. }
            | CheckerPredicate::DirectiveDisjunction { .. } | CheckerPredicate::ProofReflexiveBranch(_) | CheckerPredicate::ProofEntryRelation { .. } => return None,
        };
        let (index, ty) = roots.lookup(&predicate.binding)?;
        if ty != &predicate.ty {
            return None;
        }
        let relation = IntegerRelation::from_operator(&predicate.operator)?.complement();
        let mut failing = Self::default();
        for row in &self.0 {
            let axis = &row[index];
            let rejected = axis.keep_relation(relation, &predicate.bound);
            if !rejected.is_empty() {
                let mut row = row.clone();
                if rejected != **axis {
                    row.replace_domain(index, Rc::new(rejected));
                }
                #[cfg(feature = "internal-checker")]
                if row.symbolic_order() {
                    failing.0.extend(row.normalize_orders(&[],&mut 0)?.0);
                    continue;
                }
                failing.0.push(row);
            }
        }
        Some(failing)
    }

    #[cfg(feature = "internal-checker")]
    fn refresh_order_domains(self) -> Option<Self> {
        if !self.0.iter().any(IntegerRow::symbolic_order) {return Some(self);}
        let mut rows=Vec::new();
        let mut work=0;
        for row in self.0 {rows.extend(row.normalize_orders(&[],&mut work)?.0);}
        Some(Self(rows))
    }

    #[cfg(feature = "internal-checker")]
    fn join(self, other: Self, axis: Option<usize>) -> Self {
        self.join_equal(other, axis)
    }

    fn join_equal(mut self, mut other: Self, axis: Option<usize>) -> Self {
        if self.is_unreachable() {
            return other;
        }
        if other.is_unreachable() {
            return self;
        }
        let axis = axis.expect("both nonempty paths require a partition axis");
        if self.0.len() == 1 && other.0.len() == 1 {
            let left = &mut self.0[0];
            let right = &other.0[0];
            let canonical = left.canonical_axis(axis);
            if !left.has_projected_storage() && !right.has_projected_storage()
                && !left.has_joint_orders() && !right.has_joint_orders()
                && left.affine.is_none() && right.affine.is_none() && !left.has_closed_radix() && !right.has_closed_radix()
                && left.projected_from == right.projected_from && left.entry_key() == right.entry_key() && left.equal_axes() == right.equal_axes() && left.iter().zip(right.iter()).enumerate().all(|(index, (a, b))| {
                left.canonical_axis(index) == canonical || Rc::ptr_eq(a, b)
            }) {
                let right = other.0.pop().unwrap();
                merge_axis(left, right, canonical);
            } else {
                self.0.append(&mut other.0);
            }
            return self;
        }

        Self::compact_axis(self.0.into_iter().chain(other.0), axis)
    }

    fn overwrite(mut self, axis: usize, value: Rc<IntegerSet>, preserve_entry: bool) -> Self {
        for row in &mut self.0 {
            row.overwrite(axis, Rc::clone(&value), preserve_entry);
        }
        if self.0.len() < 2 {
            return self;
        }
        Self::compact_axis(self.0, axis)
    }

    #[cfg(feature = "internal-checker")]
    fn overwrite_affine(&mut self, axis: usize, value: &Rc<IntegerSet>, preserve_entry: bool, work: &mut usize) -> Option<()> {
        let mut output=Vec::new();
        for mut row in std::mem::take(&mut self.0) {
            let (equal, affine) = row.prepare_affine_overwrite(axis, preserve_entry, work)?;
            // Saved aliases or another coordinate in the same affine class
            // still denote the pre-write value. Otherwise project that value
            // out of the already closed region, never constrain its new value.
            let origin=match &equal {
                EqualOverwrite::Promote {axis,..}=>Some((*axis,None)),
                _=>row.affine_class(axis).and_then(|class| {
                    let other=std::iter::once(class.anchor)
                        .chain(class.members.iter().map(|&(member,_)|member))
                        .find(|&other|other!=axis)?;
                    Some((other,Some(class.between(other,axis)?)))
                }),
            };
            let projected=row.order_facts.take();
            row.overwrite_prepared(axis, Rc::clone(value), preserve_entry, equal);
            if let AffineOverwrite::Replace {old_anchor,component} = affine {
                row.replace_affine_component(old_anchor,component);
            }
            if let Some(projected)=projected {
                let zero=BigInt::default();
                let operand=|coordinate| {
                    if coordinate!=axis {return Some((coordinate,false,&zero));}
                    let (old,transform)=origin.as_ref()?;
                    Some((*old,transform.as_ref().is_some_and(|map|map.reflected),
                        transform.as_ref().map_or(&zero,|map|&map.offset)))
                };
                charge_call_work(work,projected.len())?;
                let retained=projected.iter().filter_map(|bound|
                    Some(bound.substitute(operand(bound.left)?,operand(bound.right)?)))
                    .collect::<Vec<_>>();
                output.extend(row.normalize_orders(&retained,work)?.0);
            } else {output.push(row);}
        }
        // Keep source row order even if rewriting a row makes a relation
        // disappear. Captured/anchored failure structure must not coalesce.
        self.0=output;
        Some(())
    }

    fn append_local(&mut self, values: IntegerSet) {
        self.append_shared_local(&Rc::new(values));
    }

    fn append_shared_local(&mut self, values: &Rc<IntegerSet>) {
        for row in &mut self.0 {
            row.push(Rc::clone(values));
        }
    }

    fn drop_locals(&mut self, depth: usize) {
        for row in &mut self.0 {
            row.truncate(depth);
        }
    }

    fn compact_axis(rows: impl IntoIterator<Item = IntegerRow>, axis: usize) -> Self {
        let mut joined = Self::default();
        let mut representatives = HashMap::new();
        for row in rows {
            if row.has_projected_storage() || row.affine.is_some() || row.has_closed_radix() || row.has_joint_orders() {
                // Keep the exact storage version and joint relation of this row.
                joined.0.push(row);
                continue;
            }
            let canonical = row.canonical_axis(axis);
            let values: Vec<_> = if row.equal_axes.is_none() {
                row[..axis].iter().chain(&row[axis + 1..]).map(Rc::as_ptr).collect()
            } else {
                row.iter().enumerate().filter_map(|(index, domain)|
                    (row.canonical_axis(index) != canonical).then(|| Rc::as_ptr(domain))).collect()
            };
            match representatives.entry((row.projected_from, row.entry_key(), row.equal_axes.clone(), values)) {
                std::collections::hash_map::Entry::Occupied(entry) => {
                    let target = &mut joined.0[*entry.get()];
                    merge_axis(target, row, canonical);
                }
                std::collections::hash_map::Entry::Vacant(entry) => {
                    entry.insert(joined.0.len());
                    joined.0.push(row);
                }
            }
        }
        joined
    }

    fn is_unreachable(&self) -> bool {
        self.0.is_empty()
    }

    #[cfg(any(test, feature = "internal-checker"))]
    pub(super) fn row_count(&self) -> usize {
        self.0.len()
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn remove_snapshot_axes(
        &mut self, axes: &[Option<usize>], equal_axes: &mut Vec<(usize, usize)>, work: &mut usize,
    ) -> Option<()> {
        fn visible_eq(
            equal: &[(usize, usize)], axes: &[Option<usize>], work: &mut usize,
        ) -> Option<Vec<(usize, usize)>> {
            charge_call_work(work, equal.len().saturating_mul(3))?;
            let mut promoted = HashMap::new();
            let mut output = Vec::new();
            for &(alias, root) in equal {
                let Some(alias) = axes[alias] else { continue; };
                if let Some(root) = axes[root] { output.push((alias, root)); }
                else if let Some(&root) = promoted.get(&root) { output.push((alias, root)); }
                else { promoted.insert(root, alias); }
            }
            Some(output)
        }
        *equal_axes = visible_eq(equal_axes, axes, work)?;
        for row in &mut self.0 {
            charge_call_work(work, axes.len().saturating_add(1))?;
            let eq = visible_eq(row.equal_axes(), axes, work)?;
            let mut classes=Vec::new();
            for affine in row.affine_classes() {
                let count = affine.members.len().checked_add(1)?;
                charge_call_work(work, count.saturating_mul(row.equal_axes().len().saturating_add(count)))?;
                let visible = |old: usize| axes[old].or_else(|| {
                    row.equal_axes().iter().find_map(|&(alias, root)| (root == old).then_some(axes[alias]).flatten())
                });
                let mut endpoints: Vec<_> = std::iter::once((affine.anchor, None))
                    .chain(affine.members.iter().map(|(axis, transform)| (*axis, Some(transform))))
                    .filter_map(|(old, transform)| visible(old).map(|new| (new, transform)))
                    .collect();
                endpoints.sort_unstable_by_key(|&(new, _)| new);
                match endpoints.split_first() {
                    Some((&(anchor, anchor_transform), others)) if !others.is_empty() => {
                        let inverse = anchor_transform.map(|transform| Rc::new(transform.inverse()));
                        let members = others.iter().map(|&(axis, transform)| {
                            let transform = match (&inverse, transform) {
                                (None, Some(transform)) => Rc::clone(transform),
                                (Some(inverse), None) => Rc::clone(inverse),
                                (Some(inverse), Some(transform)) => Rc::new(transform.compose(inverse)),
                                (None, None) => unreachable!("affine class has one identity anchor"),
                            };
                            (axis, transform)
                        }).collect();
                        classes.push(Rc::new(IntegerAffineAxes { anchor, members }));
                    }
                    _ => {}
                }
            }
            classes.sort_unstable_by_key(|class|class.anchor);
            row.affine=(!classes.is_empty()).then(||Rc::new(classes));
            if let Some(ProjectedEntry::Linked(old)) = row.entry.as_deref() {
                row.entry = Some(Rc::new(match axes[*old] {
                    Some(axis) => ProjectedEntry::Linked(axis),
                    None => ProjectedEntry::Detached(Rc::clone(&row.cells[*old])),
                }));
            }
            let mut index = 0;
            row.cells.retain(|_| { let keep = axes[index].is_some(); index += 1; keep });
            row.equal_axes = (!eq.is_empty()).then(|| Rc::new(eq));
        }
        Some(())
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn intervals_at(
        &self,
        row: usize,
        axis: usize,
    ) -> Option<impl ExactSizeIterator<Item = (&BigInt, &BigInt)>> {
        Some(self.0.get(row)?.get(axis)?.intervals())
    }

    #[cfg(test)]
    pub(super) fn includes(&self, coordinates: &[u128]) -> bool {
        self.includes_coordinates(coordinates)
    }

    #[cfg(test)]
    pub(super) fn includes_signed(&self, coordinates: &[i128]) -> bool {
        self.includes_coordinates(coordinates)
    }

    #[cfg(test)]
    fn includes_coordinates<T: Copy + Into<BigInt>>(&self, coordinates: &[T]) -> bool {
        self.0.iter().any(|row| {
            row.len() == coordinates.len()
                && row.equal_axes().iter().all(|&(alias, root)| Into::<BigInt>::into(coordinates[alias]) == Into::<BigInt>::into(coordinates[root]))
                && row.affine_classes().all(|class| class.members.iter().all(|(member, transform)| {
                    let input: BigInt = coordinates[class.anchor].into();
                    let output: BigInt = coordinates[*member].into();
                    output == if transform.reflected { &transform.offset - input } else { input + &transform.offset }
                }))
                && row.iter().zip(coordinates).all(|(axis, value)| {
                    axis.split(&BinaryOperator::Equal, &(*value).into())
                        .is_some_and(|(matching, _)| !matching.is_empty())
                })
        })
    }
}

#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn projected_storage_return_bills_touched_cells_not_array_extent() {
    use wosy_syntax::{SourceIdentity, SourceSpan};
    let source = SourceIdentity { project: "local".into(), package: "app".into(), path: "src/main.w".into(), revision: "sparse-cells".into() };
    let scalar = SourceSpan::new(source.clone(), super::ByteSpan { start: 1, end: 2 });
    let array = SourceSpan::new(source, super::ByteSpan { start: 3, end: 4 });
    for width in [32usize, 4096, 65536] {
        let initial = BigInt::from(12);
        let mut storage = ProjectedStorage::default();
        let ty = ScalarType::Array { element: Box::new(ScalarType::U8), length: width as u64, length_span: array.range, span: array.range };
        storage.observe_scalar(scalar.clone(), &ScalarType::U8, &initial);
        storage.observe_array(array.clone(), &ty, vec![&initial; width].into_iter());
        let buffer = Rc::as_ptr(&storage.fixed_arrays[&array].1);
        let mut touches = 0;
        for iteration in 0..128usize {
            let parent = storage.clone();
            storage.overwrite_scalar(&scalar, &ScalarType::U8, &BigInt::from(31)).unwrap();
            storage.overwrite_array_element(&array, &ScalarType::U8, iteration % width, &BigInt::from(37)).unwrap();
            assert_eq!(Rc::as_ptr(&parent.fixed_arrays[&array].1), buffer);
            assert_eq!(Rc::as_ptr(&storage.fixed_arrays[&array].1), buffer);
            drop(parent);
            storage.settle(|_, _, _| { touches += 1; Some(()) }).unwrap();
            assert_eq!(Rc::as_ptr(&storage.fixed_arrays[&array].1), buffer);
        }
        assert_eq!(touches, 256);
        eprintln!("projected-state extent={width} observed writes={touches}");
    }
}

#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn compaction_keeps_branch_specific_module_cells_with_their_input_domain() {
    use wosy_syntax::{SourceIdentity, SourceSpan};
    let declaration = SourceSpan::new(
        SourceIdentity { project: "local".into(), package: "app".into(), path: "src/main.w".into(), revision: "storage-join".into() },
        super::ByteSpan { start: 8, end: 9 },
    );
    let make_row = |entry: u8, stored: u8| {
        let mut storage = ProjectedStorage::default();
        storage.observe_scalar(declaration.clone(), &ScalarType::U8, &BigInt::from(stored));
        let mut row = IntegerRow::new(vec![Rc::new(IntegerSet::singleton(&BigInt::from(entry)))]);
        row.storage = Some(Rc::new(storage));
        row
    };
    let input = IntegerInputs(vec![make_row(0, 11)]).join_equal(IntegerInputs(vec![make_row(1, 37)]), Some(0));
    assert_eq!(input.0.len(), 2);
    let compacted = IntegerInputs::compact_axis(input.0, 0);
    let actual = compacted.0.iter().map(|row| {
        let inputs = row.cells[0].singleton_value().unwrap().clone();
        let output = row.storage.as_ref().unwrap().scalars[&declaration].1.singleton_value().unwrap().clone();
        (inputs, output)
    }).collect::<Vec<_>>();
    assert_eq!(actual, [(BigInt::from(0), BigInt::from(11)), (BigInt::from(1), BigInt::from(37))]);
}

fn merge_axis(representative: &mut IntegerRow, row: IntegerRow, axis: usize) {
    if Rc::ptr_eq(&representative[axis], &row[axis]) {
        return;
    }
    let replacement = row.cells.into_iter().nth(axis).expect("canonical integer axis");
    let previous = std::mem::replace(&mut representative[axis], replacement);
    let target = Rc::make_mut(&mut representative[axis]);
    *target = Rc::unwrap_or_clone(previous).join(std::mem::take(target));
    if representative.equal_axes.is_some() {
        let domain = Rc::clone(&representative[axis]);
        representative.replace_domain(axis, domain);
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct IntegerCheckFailure<'a> {
    pub(super) directive: OccurrenceOrdinal,
    pub(super) state: IntegerInputs,
    pub(super) axes: Vec<(&'a ReferenceBindingId, &'a ScalarType)>,
    pub(super) equal_axes: Vec<(usize, usize)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum IntegerReturn<'a> {
    Alias(&'a ReferenceBindingId),
    Const(&'a BigInt),
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct ImmutableEntryRange<'a> {
    pub(super) binding: &'a ReferenceBindingId,
    pub(super) lower: &'a BigInt,
    pub(super) upper: &'a BigInt,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct IntegerReturningPath<'a> {
    span: super::ByteSpan,
    pub(super) value: IntegerReturn<'a>,
    pub(super) ty: &'a ScalarType,
    pub(super) state: IntegerInputs,
    pub(super) axes: Vec<&'a ReferenceBindingId>,
}

pub(super) enum IntegerShowProof<'a> {
    Equality(IntegerReturn<'a>),
    Sequence(Vec<IntegerReturn<'a>>),
    #[cfg(feature = "internal-checker")]
    MixedSequence {
        formals: &'a [ReferenceBindingId],
        output: IntegerShowConstraints<'a>,
        entry: [Option<IntegerRelation>; 2],
    },
    #[cfg(feature = "internal-checker")]
    Output(IntegerShowOutput),
    #[cfg(feature = "internal-checker")]
    EntryComparison(ImmutableProofOutputComparison<'a>),
    #[cfg(feature = "internal-checker")]
    GuardedOutput {
        guard: IntegerPredicate,
        claims: GuardedOutputClaims,
    },
    Conditional {
        guard: CheckerPredicate,
        then_claim: IntegerReturn<'a>,
        else_claim: IntegerReturn<'a>,
    },
}

#[cfg(feature = "internal-checker")]
pub(super) struct ActualFlatShow<'a> {
    bound: &'a BigInt,
    relation: IntegerRelation,
    extra: ActualFlatClaim<'a>,
}

#[cfg(feature = "internal-checker")]
enum ActualFlatClaim<'a> {
    None,
    Equal(&'a BigInt),
    Impossible,
    Output(IntegerShowOutput, Option<usize>),
    Constraints(IntegerShowConstraints<'a>),
    Entry { slot: usize, relation: IntegerRelation },
    MixedEntry(IntegerShowConstraints<'a>, ActualEntryPredicates),
    Guarded {
        slot: usize,
        relation: IntegerRelation,
        bound: BigInt,
        claims: GuardedOutputClaims,
    },
}

#[cfg(feature = "internal-checker")]
enum ActualEntryPredicates {
    One { slot: usize, relation: IntegerRelation },
    Both(IntegerRelation, IntegerRelation),
}

#[cfg(feature = "internal-checker")]
impl ActualEntryPredicates {
    fn holds(&self, value: &BigInt, arguments: &[&BigInt]) -> Option<bool> {
        match self {
            Self::One { slot, relation } => Some(relation.accepts(value.cmp(arguments.get(*slot)?))),
            Self::Both(first, second) => {
                let [a, b] = arguments else { return None; };
                Some(first.accepts(value.cmp(a)) && second.accepts(value.cmp(b)))
            }
        }
    }
}

#[cfg(feature = "internal-checker")]
impl<'a> ActualFlatShow<'a> {
    pub(super) fn admit(
        proof: IntegerShowProof<'a>, mut relation: IntegerRelation, bound: &'a BigInt,
        bindings: &[ReferenceBindingId], arity: usize,
    ) -> Option<Self> {
        if bindings.len() != arity {
            return None;
        }
        let extra = match proof {
            IntegerShowProof::Equality(IntegerReturn::Const(value)) if value == bound => {
                relation = relation.intersection(IntegerRelation::from_operator(&BinaryOperator::Equal)?);
                ActualFlatClaim::None
            }
            IntegerShowProof::Equality(IntegerReturn::Const(value)) => ActualFlatClaim::Equal(value),
            IntegerShowProof::Sequence(claims) => {
                let mut expected = None;
                let mut impossible = false;
                for claim in claims {
                    let IntegerReturn::Const(value) = claim else { return None; };
                    if let Some(first) = expected {
                        impossible |= first != value;
                    } else {
                        expected = Some(value);
                    }
                }
                if impossible {
                    ActualFlatClaim::Impossible
                } else if let Some(value) = expected {
                    if value == bound {
                        relation = relation.intersection(IntegerRelation::from_operator(&BinaryOperator::Equal)?);
                        ActualFlatClaim::None
                    } else {
                        ActualFlatClaim::Equal(value)
                    }
                } else {
                    ActualFlatClaim::None
                }
            }
            IntegerShowProof::Output(IntegerShowOutput::Relation { relation: show, bound: show_bound }) if &show_bound == bound => {
                relation = relation.intersection(show);
                ActualFlatClaim::None
            }
            IntegerShowProof::Output(output) => {
                let skip = match &output {
                    IntegerShowOutput::Conjunction(atoms) => atoms.binary_search_by(|(_, literal)| literal.cmp(bound)).ok(),
                    _ => None,
                };
                if let (Some(index), IntegerShowOutput::Conjunction(atoms)) = (skip, &output) {
                    relation = relation.intersection(atoms[index].0);
                }
                ActualFlatClaim::Output(output, skip)
            }
            IntegerShowProof::MixedSequence { output, entry: [None, None], .. } => ActualFlatClaim::Constraints(output),
            IntegerShowProof::EntryComparison(entry) => {
                let slot = bindings.iter().position(|binding| binding == entry.binding)?;
                ActualFlatClaim::Entry { slot, relation: entry.relation }
            }
            IntegerShowProof::MixedSequence { formals, output, entry } if formals == bindings => {
                let checked = match entry {
                    [Some(first), None] if arity >= 1 => ActualEntryPredicates::One { slot: 0, relation: first },
                    [None, Some(second)] if arity == 2 => ActualEntryPredicates::One { slot: 1, relation: second },
                    [Some(first), Some(second)] if arity == 2 => ActualEntryPredicates::Both(first, second),
                    _ => return None,
                };
                ActualFlatClaim::MixedEntry(output, checked)
            }
            IntegerShowProof::GuardedOutput { guard, claims } => {
                let slot = bindings.iter().position(|binding| *binding == guard.binding)?;
                let relation = IntegerRelation::from_operator(&guard.operator)?;
                ActualFlatClaim::Guarded { slot, relation, bound: guard.bound, claims }
            }
            _ => return None,
        };
        Some(Self { bound, relation, extra })
    }

    pub(super) fn holds(&self, value: &BigInt, arguments: &[&BigInt]) -> Option<bool> {
        match &self.extra {
            ActualFlatClaim::Constraints(output) => return Some(output.holds_value(value)),
            ActualFlatClaim::Impossible => return Some(false),
            ActualFlatClaim::MixedEntry(output, entry) => {
                if !output.holds_value(value) {
                    return Some(false);
                }
                return entry.holds(value, arguments);
            }
            ActualFlatClaim::Entry { slot, relation } => {
                let entry = arguments.get(*slot)?;
                return Some(self.relation.accepts(value.cmp(self.bound)) && relation.accepts(value.cmp(entry)));
            }
            ActualFlatClaim::Guarded { slot, relation, bound, claims } => {
                let entry = arguments.get(*slot)?;
                if !self.relation.accepts(value.cmp(self.bound)) {
                    return Some(false);
                }
                let condition = relation.accepts((*entry).cmp(bound));
                return Some(match claims {
                    GuardedOutputClaims::Literal { yes, no } => {
                        let (relation, bound) = if condition { yes } else { no };
                        relation.accepts(value.cmp(bound))
                    }
                    GuardedOutputClaims::ImmutableEntry { yes, no } => {
                        let relation = if condition { yes } else { no };
                        relation.accepts(value.cmp(entry))
                    }
                });
            }
            _ => {}
        }
        Some(self.relation.accepts(value.cmp(self.bound)) && match &self.extra {
            ActualFlatClaim::None => true,
            ActualFlatClaim::Equal(expected) => value == *expected,
            ActualFlatClaim::Output(show, skip) => show.holds_value(value, *skip),
            _ => unreachable!(),
        })
    }
}

#[cfg(feature = "internal-checker")]
pub(super) fn holds_actual_mixed_entry(
    output: &IntegerShowConstraints<'_>, entry: &[Option<IntegerRelation>; 2],
    value: &BigInt, arguments: &[&BigInt],
) -> Option<bool> {
    if entry.iter().skip(arguments.len()).any(Option::is_some) {
        return None;
    }
    Some(output.holds_value(value) && arguments.iter().zip(entry).all(|(argument, relation)|
        relation.is_none_or(|relation| relation.accepts(value.cmp(*argument)))))
}

#[cfg(feature = "internal-checker")]
pub(super) enum GuardedOutputClaims {
    Literal { yes: (IntegerRelation, BigInt), no: (IntegerRelation, BigInt) },
    ImmutableEntry { yes: IntegerRelation, no: IntegerRelation },
}

#[cfg(feature = "internal-checker")]
pub(super) enum IntegerShowOutput {
    Relation { relation: IntegerRelation, bound: BigInt },
    Disjunction([(IntegerRelation, BigInt); 2]),
    Conjunction(Vec<(IntegerRelation, BigInt)>),
    Alternatives {
        atoms: Vec<(IntegerRelation, BigInt)>,
        clause_ends: Vec<usize>,
    },
}

#[cfg(feature = "internal-checker")]
impl IntegerShowOutput {
    fn clauses<'a>(
        atoms: &'a [(IntegerRelation, BigInt)], clause_ends: &'a [usize],
    ) -> impl Iterator<Item = &'a [(IntegerRelation, BigInt)]> {
        let mut start = 0;
        clause_ends.iter().map(move |&end| {
            let clause = &atoms[start..end];
            start = end;
            clause
        })
    }

    fn holds_value(&self, value: &BigInt, skip_conjunct: Option<usize>) -> bool {
        match self {
            Self::Relation { relation, bound } => relation.accepts(value.cmp(bound)),
            Self::Conjunction(atoms) => atoms.iter().enumerate().all(|(index, (relation, bound))|
                skip_conjunct == Some(index) || relation.accepts(value.cmp(bound))),
            Self::Disjunction([(left_relation, left), (right_relation, right)]) =>
                left_relation.accepts(value.cmp(left)) || right_relation.accepts(value.cmp(right)),
            Self::Alternatives { atoms, clause_ends } => Self::clauses(atoms, clause_ends).any(|clause|
                clause.iter().all(|(relation, bound)| relation.accepts(value.cmp(bound)))),
        }
    }

    fn normalize_union(&self, ty: &ScalarType) -> Option<IntegerSet> {
        match self {
            Self::Disjunction([(left_relation, left), (right_relation, right)]) =>
                IntegerSet::comparison_union(ty, (*left_relation, left), (*right_relation, right)),
            Self::Alternatives { atoms, clause_ends } =>
                IntegerSet::comparison_alternatives(ty, Self::clauses(atoms, clause_ends)),
            _ => None,
        }
    }
}

#[cfg(feature = "internal-checker")]
struct ForbiddenCutPair<'a> {
    lower: &'a BigInt,
    upper: &'a BigInt,
    mask: [bool; 5],
}

#[cfg(feature = "internal-checker")]
impl<'a> ForbiddenCutPair<'a> {
    fn new(first: (IntegerRelation, &'a BigInt), second: (IntegerRelation, &'a BigInt)) -> Self {
        use std::cmp::Ordering::{Equal, Greater, Less};
        let ((low, lower), (high, upper)) = if first.1 <= second.1 { (first, second) } else { (second, first) };
        let accepts = |a, b| low.accepts(a) && high.accepts(b);
        let mask = if lower == upper {
            [accepts(Less, Less), accepts(Equal, Equal), false, false, accepts(Greater, Greater)]
        } else {
            [accepts(Less, Less), accepts(Equal, Less),
             accepts(Greater, Less) && !consecutive_integer_cuts(lower, upper),
             accepts(Greater, Equal), accepts(Greater, Greater)]
        };
        Self { lower, upper, mask }
    }

    fn hits(&self, first: &BigInt, last: &BigInt) -> bool {
        let contains = |cut| first <= cut && cut <= last;
        (self.mask[0] && first < self.lower)
            || (self.mask[1] && contains(self.lower))
            || (self.mask[2] && first < self.upper && last > self.lower)
            || (self.mask[3] && contains(self.upper))
            || (self.mask[4] && last > self.upper)
    }
}

#[cfg(feature = "internal-checker")]
pub(super) fn integer_predicate_implies(
    first: (IntegerRelation, &BigInt), conclusion: (IntegerRelation, &BigInt),
    bounds: (&BigInt, &BigInt),
) -> bool {
    !ForbiddenCutPair::new(first, (conclusion.0.complement(), conclusion.1))
        .hits(bounds.0, bounds.1)
}

#[cfg(feature = "internal-checker")]
fn forbidden_guarded_cuts<'a>(
    guard: (IntegerRelation, &'a BigInt), otherwise: (IntegerRelation, &'a BigInt),
    yes: (IntegerRelation, &'a BigInt), no: (IntegerRelation, &'a BigInt),
) -> (ForbiddenCutPair<'a>, ForbiddenCutPair<'a>) {
    (
        ForbiddenCutPair::new(guard, (yes.0.complement(), yes.1)),
        ForbiddenCutPair::new(otherwise, (no.0.complement(), no.1)),
    )
}


fn binding_satisfies(
    state: &IntegerInputs,
    axes: &[&ReferenceBindingId],
    binding: &ReferenceBindingId,
    relation: IntegerRelation,
    bound: &BigInt,
) -> Option<bool> {
    let index = axes.iter().position(|known| *known == binding)?;
    Some(state.0.iter().all(|row| row[index].every(relation, bound)))
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
enum CartesianRelation {
    Never,
    Equal,
    Disjoint,
    Always,
    Order { upper_against_lower: bool, relation: IntegerRelation },
}

#[cfg(feature = "internal-checker")]
impl CartesianRelation {
    fn prepare(relation: IntegerRelation) -> Self {
        use std::cmp::Ordering::{Equal, Greater, Less};
        match (relation.accepts(Less), relation.accepts(Greater), relation.accepts(Equal)) {
            (false, false, false) => Self::Never,
            (false, false, true) => Self::Equal,
            (true, true, false) => Self::Disjoint,
            (true, true, true) => Self::Always,
            (upper_against_lower, _, _) => Self::Order { upper_against_lower, relation },
        }
    }

    fn holds(self, result: &IntegerSet, old: &IntegerSet) -> Option<bool> {
        Some(match self {
            Self::Never => false,
            Self::Equal => result.singleton_value().is_some_and(|value| Some(value) == old.singleton_value()),
            Self::Disjoint => result.is_disjoint(old),
            Self::Always => true,
            Self::Order { upper_against_lower, relation } => {
                let (result_min, result_max) = result.extremes()?;
                let (old_min, old_max) = old.extremes()?;
                let worst = if upper_against_lower { result_max.cmp(old_min) } else { result_min.cmp(old_max) };
                relation.accepts(worst)
            }
        })
    }
}

#[cfg(feature = "internal-checker")]
pub(super) struct ImmutableProofOutputComparison<'a> {
    binding: &'a ReferenceBindingId,
    relation: IntegerRelation,
    other: Option<(&'a ReferenceBindingId, CartesianRelation)>,
}

#[cfg(feature = "internal-checker")]
impl<'a> ImmutableProofOutputComparison<'a> {
    pub(super) fn prepare(
        body: &'a FunctionCallSites, slot: usize, ty: &ScalarType, relation: IntegerRelation,
    ) -> Option<Self> {
        let bindings = body.boundary.checker_parameter_bindings.as_deref()?;
        let parameters = body.boundary.parameters.as_slice();
        let binding = bindings.get(slot)?;
        if &parameters.get(slot)?.ty != ty {
            return None;
        }
        let other = match (bindings, parameters) {
            ([_, other], [_, parameter]) if slot == 0 && &parameter.ty == ty => Some(other),
            ([other, _], [parameter, _]) if slot == 1 && &parameter.ty == ty => Some(other),
            _ => None,
        }.map(|other| (other, CartesianRelation::prepare(relation)));
        Some(Self { binding, relation, other })
    }

    pub(super) fn holds_existential_witness(
        &self, paths: &[IntegerReturningPath<'_>], domain: &IntegerSet, output: Option<&IntegerShowConstraints<'_>>,
    ) -> Option<bool> {
        let equal = IntegerRelation::from_operator(&BinaryOperator::Equal)?;
        let reversed = self.relation.reversed();
        let reflexive = self.relation.accepts(std::cmp::Ordering::Equal);
        for path in paths {
            let witness = path.axes.iter().position(|known| *known == self.binding)?;
            let (returned, comparison) = match path.value {
                IntegerReturn::Const(value) => {
                    if output.is_some_and(|bounds| !bounds.holds_value(value)) {
                        return Some(false);
                    }
                    for row in &path.state.0 {
                        let candidate = &row[witness];
                        let matches = if self.relation == equal {
                            candidate.singleton_value() == Some(value)
                        } else {
                            candidate.every_at_extremes(reversed, value)
                        };
                        if !matches || !candidate.is_subset_of(domain) {
                            return Some(false);
                        }
                    }
                    continue;
                }
                IntegerReturn::Alias(binding) if binding != self.binding => {
                    let (other, comparison) = self.other?;
                    if binding != other {
                        return None;
                    }
                    (path.axes.iter().position(|known| *known == other)?, Some(comparison))
                }
                IntegerReturn::Alias(_) if reflexive => (witness, None),
                IntegerReturn::Alias(_) => return Some(false),
            };
            let holds = match output {
                Some(bounds) => Self::holds_existential_alias_rows(path, witness, returned, comparison, domain,
                    |values| bounds.holds_set(values)),
                None => Self::holds_existential_alias_rows(path, witness, returned, comparison, domain, |_| true),
            };
            if !holds? {
                return Some(false);
            }
        }
        Some(true)
    }

    fn holds_existential_alias_rows(
        path: &IntegerReturningPath<'_>, witness: usize, returned: usize,
        comparison: Option<CartesianRelation>, domain: &IntegerSet, bounds_hold: impl Fn(&IntegerSet) -> bool,
    ) -> Option<bool> {
        for row in &path.state.0 {
            let candidate = &row[witness];
            let output = &row[returned];
            if let Some(comparison) = comparison {
                if !comparison.holds(output, candidate)? {
                    return Some(false);
                }
            }
            if !bounds_hold(output) || !candidate.is_subset_of(domain) {
                return Some(false);
            }
        }
        Some(true)
    }

    pub(super) fn holds(
        &self, paths: &[IntegerReturningPath<'_>], output: Option<(IntegerRelation, &BigInt)>,
    ) -> Option<bool> {
        let mut proved = true;
        for path in paths {
            match path.value {
                IntegerReturn::Alias(alias) if alias != self.binding => {
                    let (other, comparison) = self.other?;
                    if alias != other {
                        return None;
                    }
                    if !proved {
                        continue;
                    }
                    let returned = path.axes.iter().position(|known| *known == alias)?;
                    let old = path.axes.iter().position(|known| *known == self.binding)?;
                    for row in &path.state.0 {
                        let result = &row[returned];
                        if !output.is_none_or(|(relation, bound)| result.every_at_extremes(relation, bound))
                            || !comparison.holds(result, &row[old])?
                        {
                            proved = false;
                            break;
                        }
                    }
                }
                IntegerReturn::Alias(_) if proved => {
                    proved = self.relation.accepts(std::cmp::Ordering::Equal) && match output {
                        Some((relation, bound)) => path.output_satisfies(relation, bound)?,
                        None => true,
                    };
                }
                IntegerReturn::Const(value) if proved => {
                    proved = output.is_none_or(|(relation, bound)| relation.accepts(value.cmp(bound)))
                        && path.binding_satisfies(self.binding, self.relation.reversed(), value)?;
                }
                _ => {}
            }
        }
        Some(proved)
    }
}

fn shows_return_equality(
    state: &IntegerInputs,
    axes: &[&ReferenceBindingId],
    value: &IntegerReturn<'_>,
    claim: &IntegerReturn<'_>,
) -> Option<bool> {
    if state.is_unreachable() {
        return Some(true);
    }
    match (value, claim) {
        (IntegerReturn::Const(actual), IntegerReturn::Const(expected)) => Some(actual == expected),
        (IntegerReturn::Alias(actual), IntegerReturn::Alias(expected)) => {
            (actual == expected).then_some(true)
        }
        (IntegerReturn::Const(value), IntegerReturn::Alias(binding))
        | (IntegerReturn::Alias(binding), IntegerReturn::Const(value)) => binding_satisfies(
            state,
            axes,
            binding,
            IntegerRelation::from_operator(&BinaryOperator::Equal)?,
            value,
        ),
    }
}

impl IntegerReturningPath<'_> {
    fn singleton_return(&self) -> Option<&BigInt> {
        match self.value {
            IntegerReturn::Const(value) => Some(value),
            IntegerReturn::Alias(binding) => self.state.singleton_at(self.axes.iter().position(|id| *id == binding)?),
        }
    }

    pub(super) fn binding_satisfies(
        &self,
        binding: &ReferenceBindingId,
        relation: IntegerRelation,
        bound: &BigInt,
    ) -> Option<bool> {
        binding_satisfies(&self.state, &self.axes, binding, relation, bound)
    }

    pub(super) fn output_satisfies(&self, relation: IntegerRelation, bound: &BigInt) -> Option<bool> {
        match self.value {
            IntegerReturn::Alias(binding) => self.binding_satisfies(binding, relation, bound),
            IntegerReturn::Const(value) => Some(relation.accepts(value.cmp(bound))),
        }
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn covers_immutable_entry_domain(
        &self, first: ImmutableEntryRange<'_>, second: Option<ImmutableEntryRange<'_>>,
    ) -> bool {
        if self.axes.first() != Some(&first.binding) {
            return false;
        }
        match second {
            None => self.state.0.iter().any(|row| row[0].covers_closed(first.lower, first.upper)),
            Some(second) if self.axes.get(1) == Some(&second.binding) => self.state.0.iter().any(|row| {
                row[0].covers_closed(first.lower, first.upper) && row[1].covers_closed(second.lower, second.upper)
            }),
            Some(_) => false,
        }
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn output_disjoint_from(&self, domain: &IntegerSet) -> Option<bool> {
        match self.value {
            IntegerReturn::Const(value) => Some(!domain.covers_closed(value, value)),
            IntegerReturn::Alias(binding) => {
                let axis = self.axes.iter().position(|known| *known == binding)?;
                Some(self.state.0.iter().all(|row| row[axis].is_disjoint(domain)))
            }
        }
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn output_satisfies_constraints_avoiding(
        &self, output: &IntegerShowConstraints<'_>, forbidden: &IntegerSet,
    ) -> Option<bool> {
        match self.value {
            IntegerReturn::Const(value) => Some(output.holds_value(value) && !forbidden.covers_closed(value, value)),
            IntegerReturn::Alias(binding) => {
                let axis = self.axes.iter().position(|known| *known == binding)?;
                Some(self.state.0.iter().all(|row| output.holds_set_avoiding(&row[axis], forbidden)))
            }
        }
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn output_satisfies_constraints(&self, output: &IntegerShowConstraints<'_>) -> Option<bool> {
        match self.value {
            IntegerReturn::Const(value) => Some(output.holds_value(value)),
            IntegerReturn::Alias(binding) => {
                let axis = self.axes.iter().position(|known| *known == binding)?;
                Some(self.state.0.iter().all(|row| output.holds_set(&row[axis])))
            }
        }
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn output_satisfies_existential_literal(
        &self, relation: IntegerRelation, witness: &BigInt, output: &IntegerShowConstraints<'_>,
    ) -> Option<bool> {
        match self.value {
            IntegerReturn::Const(value) => Some(relation.accepts(value.cmp(witness)) && output.holds_value(value)),
            IntegerReturn::Alias(binding) => {
                let axis = self.axes.iter().position(|known| *known == binding)?;
                Some(self.state.0.iter().all(|row|
                    row[axis].every_at_extremes(relation, witness) && output.holds_set(&row[axis])))
            }
        }
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn output_within(&self, allowed: &IntegerSet) -> Option<bool> {
        match self.value {
            IntegerReturn::Alias(binding) => {
                let axis = self.axes.iter().position(|known| *known == binding)?;
                Some(self.state.0.iter().all(|row| row[axis].is_subset_of(allowed)))
            }
            IntegerReturn::Const(value) => Some(allowed.contains(value)),
        }
    }

    #[cfg(feature = "internal-checker")]
    fn shows_output_with_bound(
        &self, relation: IntegerRelation, bound: &BigInt, show: Option<&IntegerShowOutput>,
        skip_conjunct: Option<usize>, allowed: &mut Option<IntegerSet>,
    ) -> Option<bool> {
        match self.value {
            IntegerReturn::Const(value) => Some(relation.accepts(value.cmp(bound))
                && show.is_none_or(|show| show.holds_value(value, skip_conjunct))),
            IntegerReturn::Alias(binding) => {
                let axis = self.axes.iter().position(|known| *known == binding)?;
                for row in &self.state.0 {
                    let values = &row[axis];
                    if !values.every_at_extremes(relation, bound) {
                        return Some(false);
                    }
                    let shown = match show {
                        None => true,
                        Some(IntegerShowOutput::Relation { relation, bound }) => values.every_at_extremes(*relation, bound),
                        Some(IntegerShowOutput::Conjunction(atoms)) => atoms.iter().enumerate().all(|(index, (relation, bound))| {
                            skip_conjunct == Some(index) || values.every_at_extremes(*relation, bound)
                        }),
                        Some(show @ (IntegerShowOutput::Disjunction(_) | IntegerShowOutput::Alternatives { .. })) => {
                            let domain = match allowed {
                                Some(domain) => domain,
                                None => allowed.insert(show.normalize_union(self.ty)?),
                            };
                            values.is_subset_of(domain)
                        }
                    };
                    if !shown {
                        return Some(false);
                    }
                }
                Some(true)
            }
        }
    }

    fn shows(self, proof: &IntegerShowProof<'_>) -> Option<bool> {
        let (guard, then_claim, else_claim) = match proof {
            IntegerShowProof::Equality(claim) => return shows_return_equality(&self.state, &self.axes, &self.value, claim),
            IntegerShowProof::Sequence(_) => return None,
            #[cfg(feature = "internal-checker")]
            IntegerShowProof::Output(_) | IntegerShowProof::EntryComparison(_)
            | IntegerShowProof::GuardedOutput { .. } | IntegerShowProof::MixedSequence { .. } => return None,
            IntegerShowProof::Conditional { guard, then_claim, else_claim } => (guard, then_claim, else_claim),
        };
        let (yes, no) = match guard {
            CheckerPredicate::Boolean(true) => (self.state, IntegerInputs::default()),
            CheckerPredicate::Boolean(false) => (IntegerInputs::default(), self.state),
            CheckerPredicate::NamedBoolEntry { .. } | CheckerPredicate::EntryDomain { .. }
            | CheckerPredicate::DirectiveDisjunction { .. } | CheckerPredicate::ProofReflexiveBranch(_) | CheckerPredicate::ProofEntryRelation { .. } => return None,
            CheckerPredicate::Integer(predicate) => {
                let index = self.axes.iter().position(|binding| **binding == predicate.binding)?;
                self.state.split_equal_axis(index, &predicate.operator, &predicate.bound)?
            }
        };
        Some(
            shows_return_equality(&yes, &self.axes, &self.value, then_claim)?
                && shows_return_equality(&no, &self.axes, &self.value, else_claim)?,
        )
    }

}

#[cfg(feature = "internal-checker")]
pub(super) struct ContextualUnitRefutation {
    pub(super) entry: BigInt,
    pub(super) exit: BigInt,
    pub(super) explicit: Option<BigInt>,
}

/// Checks one arbitrary typed contextual Unit root in the ordinary symbolic
/// row evaluator. Hidden copies preserve the original explicit argument
/// and contextual entry even if the body subsequently changes either place.
#[cfg(feature = "internal-checker")]
pub(super) fn check_symbolic_contextual_unit(
    calls: &FunctionCallSites, amount: Option<&BigInt>, add: bool,
    sink: &mut dyn for<'row> FnMut(IntegerCheckFailure<'row>),
) -> Option<(bool, Option<ContextualUnitRefutation>)> {
    let (formal, ty) = calls.contextual_formal()?;
    if !matches!(calls.boundary.results.as_slice(), [out] if out.ty == ScalarType::Unit)
        || !calls.call_occurrences.is_empty() || !calls.allocation_length_calls.is_empty()
    {
        return None;
    }
    let explicit = match calls.boundary.parameters.as_slice() {
        [] => None,
        [parameter] if parameter.ordinal == 0 && is_integer_type(&parameter.ty) => {
            let [binding] = calls.boundary.checker_parameter_bindings.as_deref()? else { return None; };
            Some((binding, &parameter.ty, ReferenceBindingId {
                kind: super::ReferenceBindingKind::CheckerSnapshotField(1), ..binding.clone()
            }))
        }
        _ => return None,
    };
    if amount.is_none() && !explicit.as_ref().is_some_and(|(_, argument_ty, _)| *argument_ty == ty) {
        return None;
    }
    let snapshots = ReferenceBindingId {
        kind: super::ReferenceBindingKind::CheckerSnapshotField(0), ..formal.clone()
    };
    let mut roots = IntegerRoots {
        allow_ordinary_contextual_places: true,
        allow_extended_scalar_locals: true,
        symbolic_context_work: Some(0),
        symbolic_context_entry_amount: amount.is_none(),
        ..IntegerRoots::default()
    };
    let mut rows = IntegerInputs(vec![IntegerRow::new(vec![Rc::new(IntegerSet::from_type(ty)?)])]);
    roots.add(formal, ty);
    rows.append_ordinary_copy(0, &mut roots)?;
    roots.add(&snapshots, ty);
    if let Some((binding, ty, snapshot)) = &explicit {
        let [row] = rows.0.as_mut_slice() else { return None; };
        charge_call_work(roots.symbolic_context_work.as_mut()?, row.equal_axes().len().saturating_add(4))?;
        let domain = Rc::new(IntegerSet::from_type(ty)?);
        row.push(Rc::clone(&domain));
        roots.add(binding, ty);
        row.append_alias(2, domain);
        roots.add(snapshot, ty);
    }
    let mut checked = IntegerFailureCollection {
        continuation: IntegerRequirementContinuation::Empty,
        projected: None, allow_projected_calls: false, allow_contextual_local_transfers: false,
        sink: &mut |failure| sink(failure),
    };
    let mut imports: &mut [Option<ImportedLocal<'_>>] = &mut [];
    let IntegerControl::Continue(rows) = walk_integer_block::<false, true, _>(
        calls, &mut roots, calls.structure.root, rows, None, None, &mut None, &mut Some(&mut checked),
        &mut imports, (),
    )? else { return None; };
    let active = roots.reached_obligation || !rows.is_unreachable();
    let work = roots.symbolic_context_work.as_mut()?;
    let (type_min, type_max) = super::typecheck::integer_bounds(ty)?;
    let mut first_refutation = None;
    let width = if explicit.is_some() { 4 } else { 2 };
    for row in rows.0 {
        charge_call_work(work, 3 + 2 * width)?;
        if row.len() != width || row.entry.is_some() { return None; }
        let (entry_axis, exit_axis) = (row.canonical_axis(1), row.canonical_axis(0));
        let related = |from, to| row.affine_class(from)?.between(from, to);
        // A typed exact amount on this row is the same checked
        // translation as a written literal. Keep the original contextual
        // entry and exit relation rather than projecting either axis.
        let amount = match amount {
            Some(literal) => literal,
            None => row.get(3)?.singleton_value()?,
        };
        let expected_at = |entry: &BigInt| if add { entry + amount } else { entry - amount };
        let (old_min, old_max) = row.get(1)?.extremes()?;
        // Translation is monotone, even for a disconnected row. Check both
        // extrema of every surviving entry domain before exposing a result.
        let expected_min = expected_at(old_min);
        let expected_max = expected_at(old_max);
        if expected_min < type_min || expected_max > type_max { return None; }
        if first_refutation.is_some() { continue; }
        let (new_min, new_max) = row.first()?.extremes()?;
        let counterexample = |entry: &BigInt, exit: &BigInt| -> Option<ContextualUnitRefutation> {
            let explicit = if explicit.is_some() {
                // Extend the same row, including an explicit operand that
                // remains an affine view of either reported coordinate.
                let slot = row.canonical_axis(3);
                Some(if slot == entry_axis { entry.clone() }
                    else if slot == exit_axis { exit.clone() }
                    else if let Some(view) = related(entry_axis, slot) { view.apply_point(entry) }
                    else if let Some(view) = related(exit_axis, slot) { view.apply_point(exit) }
                    else { row.get(3)?.extremes()?.0.clone() })
            } else { None };
            Some(ContextualUnitRefutation { entry: entry.clone(), exit: exit.clone(), explicit })
        };
        if exit_axis == entry_axis {
            if &expected_min != old_min {
                first_refutation = Some(counterexample(old_min, old_min)?);
            }
        } else if let Some(transition) = related(entry_axis, exit_axis) {
            // Two affine functions agree on the entire sparse entry set
            // exactly when they agree at both extrema. Never pair unrelated
            // marginals of a joint contextual transition.
            for (entry, expected) in [(old_min, &expected_min), (old_max, &expected_max)] {
                let exit = transition.apply_point(entry);
                if &exit != expected {
                    first_refutation = Some(counterexample(entry, &exit)?);
                    break;
                }
            }
        } else {
            for (entry, exit, expected) in [
                (old_min, new_min, &expected_min), (old_min, new_max, &expected_min), (old_max, new_min, &expected_max),
            ] {
                if expected != exit {
                    first_refutation = Some(counterexample(entry, exit)?);
                    break;
                }
            }
        }
    }
    Some((active, first_refutation))
}

enum IntegerControl<'a> {
    Continue(IntegerInputs),
    Returned,
    Fail(IntegerCheckFailure<'a>),
    PendingCall(ExactCallEffect<'a>),
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum ProofCoverage<T> {
    Applicable(T),
    NoApplicableInputs,
}

#[cfg(test)]
pub(super) fn check_integer_requirements(
    calls: &FunctionCallSites,
) -> Option<Result<(), IntegerCheckFailure<'_>>> {
    check_integer_requirement_activity(calls).map(|result| result.map(drop))
}

pub(super) fn check_integer_requirement_activity(
    calls: &FunctionCallSites,
) -> Option<Result<bool, IntegerCheckFailure<'_>>> {
    run_integer_callable::<false, false, _>(calls, integer_tail_type(calls), None, None, &mut [], None, None, None, false, ())
        .map(|result| result.map(|coverage| matches!(coverage, ProofCoverage::Applicable(true))))
}

pub(super) fn collect_integer_requirement_failures(
    calls: &FunctionCallSites,
) -> Option<(bool, Vec<IntegerCheckFailure<'_>>)> {
    let mut failures = Vec::new();
    let mut sink = |failure| failures.push(failure);
    let (active, _) = collect_integer_requirement_failures_with_calls(calls, IntegerRequirementEntry::Arbitrary, None, false, false, &mut sink)?;
    Some((active, failures))
}

pub(super) enum IntegerRequirementEntry<'a> {
    Arbitrary,
    Exact(&'a [&'a BigInt]),
    Projected { slot: usize, values: Rc<IntegerSet>, fixed: Option<&'a BigInt> },
}

#[cfg(feature = "internal-checker")]
pub(super) struct CallableHistoryEntry(IntegerInputs);

pub(super) enum IntegerRequirementContinuation {
    Feasible,
    Empty,
    Projected(Rc<IntegerSet>),
}

struct IntegerFailureCollection<'a, 'sink> {
    continuation: IntegerRequirementContinuation,
    projected: Option<(usize, IntegerRow)>,
    allow_projected_calls: bool,
    allow_contextual_local_transfers: bool,
    sink: &'sink mut dyn FnMut(IntegerCheckFailure<'a>),
}

pub(super) fn collect_integer_requirement_failures_with_calls<'a>(
    calls: &'a FunctionCallSites,
    entry: IntegerRequirementEntry<'_>,
    handle_call: Option<&mut ActualCallHandler<'a, '_>>,
    allow_projected_calls: bool,
    allow_contextual_local_transfers: bool,
    sink: &mut dyn FnMut(IntegerCheckFailure<'a>),
) -> Option<(bool, IntegerRequirementContinuation)> {
    collect_integer_requirement_failures_in_scope(calls, entry, handle_call, allow_projected_calls, allow_contextual_local_transfers, sink, ())
}

#[cfg(feature = "internal-checker")]
pub(super) fn collect_ordered_root_requirement_failures<'a>(
    calls: &'a FunctionCallSites, body: &'a super::ScalarBlock, allow_ordinary_integer_locals: bool,
    allow_extended_scalar_locals: bool,
) -> Option<(bool, Vec<IntegerCheckFailure<'a>>)> {
    let mut failures = Vec::new();
    let mut sink = |failure| failures.push(failure);
    let (active, _) = if allow_ordinary_integer_locals && (calls.structure.has_ordinary_integer_operations()
        || ordinary_tail_type(calls, true) == Some(&ScalarType::Bool)) {
        collect_integer_requirement_failures_in_scope(
            calls, IntegerRequirementEntry::Arbitrary, None, false, false, &mut sink, OrderedRootConditions::<true, true>(body, allow_extended_scalar_locals),
        )
    } else {
        collect_integer_requirement_failures_in_scope(
            calls, IntegerRequirementEntry::Arbitrary, None, false, false, &mut sink, OrderedRootConditions::<true>(body, false),
        )
    }?;
    Some((active, failures))
}

#[cfg(feature = "internal-checker")]
pub(super) enum CallableHistoryCompletion {
    Exhausted(bool),
    LimitReached,
}

#[cfg(feature = "internal-checker")]
pub(super) struct UnitHistoryPiece {
    storage: Option<Rc<ProjectedStorage>>,
    domains: Vec<Rc<IntegerSet>>,
    orders: Vec<difference_bounds::Arc>,
    sum_facts: Option<Rc<Vec<additive_rows::SumFact>>>,
    steps: ReturnHistory,
}

#[cfg(feature = "internal-checker")]
pub(super) enum CallableHistoryCall {
    UnitPartitions(Vec<UnitHistoryPiece>),
    ScalarPartitions(Vec<IntegerReturnPartition>, Vec<ReturnHistory>),
    ScalarPairPartitions(ProjectedIntegerPair, Vec<ReturnHistory>),
}

#[cfg(feature = "internal-checker")]
pub(super) type CallableHistoryCallHandler<'run> = dyn FnMut(
    &FunctionCallSites, OccurrenceOrdinal, &CheckedCallSignature, NestedIntegerArgument<'_>,
    Vec<CallableHistoryStep>,
) -> Option<CallableHistoryCall> + 'run;

#[cfg(feature = "internal-checker")]
fn accept_callable_history_return(
    histories: &std::cell::RefCell<CallableHistories<'_>>, result: CallableHistoryCall, expected: &ScalarType,
) -> Option<ActualCallResult> {
    match result {
        CallableHistoryCall::UnitPartitions(pieces) if *expected == ScalarType::Unit => {
            let mut trace = histories.borrow_mut();
            if trace.received_unit_paths.is_some() { return None; }
            trace.received_unit_paths = Some(pieces);
            Some(ActualCallResult::Unit)
        }
        CallableHistoryCall::ScalarPartitions(pieces, steps) if is_integer_type(expected) && pieces.len() == steps.len() => {
            let mut trace = histories.borrow_mut();
            if trace.scalar_return_steps.is_some() { return None; }
            trace.scalar_return_steps = Some(steps);
            Some(ActualCallResult::PartitionedInteger(pieces))
        }
        CallableHistoryCall::ScalarPairPartitions(pair, steps) if is_integer_type(expected) && pair.pieces.len() == steps.len() => {
            let mut trace = histories.borrow_mut();
            if trace.scalar_return_steps.is_some() { return None; }
            trace.scalar_return_steps = Some(steps);
            Some(ActualCallResult::PartitionedIntegerPair(pair))
        }
        _ => None,
    }
}

#[cfg(all(test, feature = "internal-checker"))]
pub(super) fn search_closed_callable_histories(
    calls: &FunctionCallSites, entry: IntegerRequirementEntry<'_>, work: &std::cell::Cell<usize>,
    nested: Option<&mut CallableHistoryCallHandler<'_>>,
    select: impl FnMut(IntegerCheckFailure<'_>, Vec<CallableHistoryStep>) -> Option<bool>,
) -> Option<CallableHistoryCompletion> {
    search_callable_history_frame(calls, entry, work, None, false, HistoryFrameEffects::None, nested, select).map(|(end, _)| end)
}

#[cfg(feature = "internal-checker")]
pub(super) fn search_callable_history_frame(
    calls: &FunctionCallSites, entry: IntegerRequirementEntry<'_>, work: &std::cell::Cell<usize>,
    step_owner: Option<usize>, capture_unit: bool, frame_effects: HistoryFrameEffects<'_>, mut nested: Option<&mut CallableHistoryCallHandler<'_>>,
    mut select: impl FnMut(IntegerCheckFailure<'_>, Vec<CallableHistoryStep>) -> Option<bool>,
) -> Option<(CallableHistoryCompletion, Vec<UnitHistoryPiece>)> {
    if capture_unit && !calls.checker_returns_unit() { return None; }
    let histories = std::cell::RefCell::new(CallableHistories {
        shared: false,
        work, outgoing_call: None, scalar_return_steps: None, step_owner, stopped: false, nodes: Vec::new(), interned: HashMap::new(),
        unit_return_arity: capture_unit.then(|| calls.boundary.parameters.iter().filter(|p| !matches!(p.ty, ScalarType::F32 | ScalarType::F64)).count()), unit_return_paths: None, received_unit_paths: None,
    });
    let mut unsupported = false;
    let mut sink = |mut failure: IntegerCheckFailure<'_>| {
        let mut trace = histories.borrow_mut();
        let selected = (|| {
            let history = failure.state.0.first()?.callable_history;
            trace.charge(failure.state.0.len().saturating_add(failure.axes.len()))?;
            let steps = trace.steps(history)?;
            // The driver submits one complete structural packet.
            for row in &mut failure.state.0 {
                if row.callable_history != history { return None; }
                row.callable_history = 0;
            }
            select(failure, steps)
        })();
        match selected {
            Some(true) => trace.stopped = true,
            Some(false) => {}
            None => { unsupported = true; trace.stopped = true; }
        }
    };
    let allow_calls = nested.is_some();
    let mut call = |caller: &FunctionCallSites, site, signature: &CheckedCallSignature,
                    argument: NestedIntegerArgument<'_>, expected: &ScalarType| {
        let history = histories.borrow_mut().outgoing_call.take()?;
        let returned = nested.as_deref_mut()?(caller, site, signature, argument, history)?;
        accept_callable_history_return(&histories, returned, expected)
    };
    let result = if matches!(frame_effects, HistoryFrameEffects::ClosedBooleanRoot) {
        if allow_calls || capture_unit
            || (!calls.checker_returns_unit() && ordinary_tail_type(calls, true) != Some(&ScalarType::Bool))
        { return None; }
        collect_integer_requirement_failures_in_scope(calls, entry, None, false, false,
            &mut sink, TrackCallableHistory::<true>(&histories, frame_effects))
    } else if matches!(frame_effects, HistoryFrameEffects::ScopedContextualScalar | HistoryFrameEffects::ScopedContextualAdditive | HistoryFrameEffects::ClosedConditionalScalar | HistoryFrameEffects::ClosedRadixUnit | HistoryFrameEffects::ClosedAdditiveUnit | HistoryFrameEffects::Snapshot) {
        if allow_calls || capture_unit || !calls.checker_returns_unit() { return None; }
        collect_integer_requirement_failures_in_scope(calls, entry, None, false, false,
            &mut sink, TrackCallableHistory::<true>(&histories, frame_effects))
    } else {
        collect_integer_requirement_failures_in_scope(calls, entry,
            if allow_calls { Some(&mut call) } else { None }, allow_calls, false,
            &mut sink, TrackCallableHistory::<false>(&histories, frame_effects))
    };
    if unsupported { return None; }
    if histories.borrow().stopped { return Some((CallableHistoryCompletion::LimitReached, Vec::new())); }
    let (active, _) = result?;
    let pieces = if capture_unit {
        histories.borrow_mut().unit_return_paths.take()?
    } else { Vec::new() };
    Some((CallableHistoryCompletion::Exhausted(active), pieces))
}

#[cfg(feature = "internal-checker")]
pub(super) fn search_independent_integer_leaf(
    calls: &FunctionCallSites, work: &std::cell::Cell<usize>,
    mut select: impl FnMut(IntegerCheckFailure<'_>, Vec<CallableHistoryStep>) -> Option<bool>,
) -> Option<CallableHistoryCompletion> {
    let [output] = calls.boundary.results.as_slice() else { return None; };
    if !is_integer_type(&output.ty) || !calls.call_occurrences.is_empty() { return None; }
    let history = std::cell::RefCell::new(CallableHistories {
        shared: false, work, nodes: Vec::new(), interned: HashMap::new(),
        step_owner: None, stopped: false, outgoing_call: None, scalar_return_steps: None,
        unit_return_arity: None, unit_return_paths: None, received_unit_paths: None,
    });
    history.borrow().charge(calls.occurrences.len().saturating_add(calls.boundary.parameters.len()))?;
    // There is no receiving call. Trace all exact typed return paths
    // without attempting to cache or compose an invented caller receipt.
    let mut cursor = ExactCallCursor::arbitrary_root(calls, &output.ty)?;
    cursor.roots.callable_history = Some(&history);
    if calls.structure.checker_has_extended_scalar_local { cursor.allow_extended_scalar_locals(); }
    let mut unpublishable = false;
    let progress = cursor.advance::<true>(calls, None, false, false, false, true, &mut |mut failure| {
        let mut trace = history.borrow_mut();
        let selected = (|| {
            let node = failure.state.0.first()?.callable_history;
            trace.charge(failure.state.0.len().saturating_add(failure.axes.len()))?;
            let steps = trace.steps(node)?;
            for row in &mut failure.state.0 {
                if row.callable_history != node { return None; }
                row.callable_history = 0;
            }
            select(failure, steps)
        })();
        match selected {
            Some(true) => trace.stopped = true,
            Some(false) => {}
            None => { unpublishable = true; trace.stopped = true; }
        }
    });
    if unpublishable { return None; }
    if history.borrow().stopped { return Some(CallableHistoryCompletion::LimitReached); }
    match progress? {
        ExactCallProgress::Done { active, result: ActualCallResult::Unit | ActualCallResult::EmptyUnit } =>
            Some(CallableHistoryCompletion::Exhausted(active)),
        _ => None,
    }
}

#[cfg(all(test, feature = "internal-checker"))]
pub(super) fn test_prepare_pure_observed_return_argument(
    calls: &FunctionCallSites, input: &BigInt, storage: ProjectedStorage, allow_current: bool,
) -> Option<BigInt> {
    let [parameter] = calls.boundary.parameters.as_slice() else { return None; };
    let [formal] = calls.boundary.checker_parameter_bindings.as_deref()? else { return None; };
    let [block] = calls.structure.blocks.as_slice() else { return None; };
    let [item] = block.items.as_slice() else { return None; };
    let BlockItemKind::FinalOutput(slot) = item.kind else { return None; };
    let mut roots = IntegerRoots::default();
    roots.add(formal, &parameter.ty);
    let work = std::cell::Cell::new(0);
    let tracker = std::cell::RefCell::new(CallableHistories {
        shared: false, work: &work, outgoing_call: None, scalar_return_steps: None, step_owner: None,
        stopped: false, nodes: Vec::new(), interned: HashMap::new(),
        unit_return_arity: None, unit_return_paths: None, received_unit_paths: None,
    });
    roots.callable_history = Some(&tracker);
    let mut row = exact_integer_entry_row(&[input]);
    row.storage = Some(Rc::new(storage));
    if allow_current {
        observed_integer::evaluate(calls, slot.expression, &roots, &mut row)
    } else {
        observed_integer::evaluate_pure_argument(calls, slot.expression, &roots, &mut row)
    }
}

#[cfg(all(test, feature = "internal-checker"))]
pub(super) fn test_first_complete_history_packet(
    calls: &FunctionCallSites, mut inspect: impl FnMut(IntegerCheckFailure<'_>),
) -> Option<()> {
    // Two separately represented incoming exact rows, both at the genuine
    // start of the same prepared body. No branch labels or histories invented.
    let [parameter] = calls.boundary.parameters.as_slice() else { return None; };
    let [binding] = calls.boundary.checker_parameter_bindings.as_deref()? else { return None; };
    if parameter.ty != ScalarType::U8 { return None; }
    let mut roots = IntegerRoots { parameters: 1, ..IntegerRoots::default() };
    roots.add(binding, &parameter.ty);
    let work = std::cell::Cell::new(0);
    let tracker = std::cell::RefCell::new(CallableHistories {
        shared: false,
        work: &work, outgoing_call: None, scalar_return_steps: None, step_owner: None,
        stopped: false, nodes: Vec::new(), interned: HashMap::new(),
        unit_return_arity: None, unit_return_paths: None, received_unit_paths: None,
    });
    roots.callable_history = Some(&tracker);
    let mut selected = false;
    let mut sink = |failure| {
        assert!(!selected, "cap 1");
        selected = true;
        inspect(failure);
        tracker.borrow_mut().stopped = true;
    };
    let mut collection = Some(IntegerFailureCollection {
        continuation: IntegerRequirementContinuation::Empty, projected: None,
        allow_projected_calls: false, allow_contextual_local_transfers: false, sink: &mut sink,
    });
    let inputs = IntegerInputs([BigInt::from(0u8), BigInt::from(7u8)].iter()
        .map(|value| exact_integer_entry_row(&[value])).collect());
    let mut failures = collection.as_mut();
    let mut imports: &mut [Option<ImportedLocal<'_>>] = &mut [];
    let _ = walk_integer_block::<false, true, _>(calls, &mut roots, calls.structure.root, inputs, None,
        None, &mut None, &mut failures, &mut imports, TrackCallableHistory::<false>(&tracker, HistoryFrameEffects::None));
    selected.then_some(())
}

#[cfg(feature = "internal-checker")]
fn finish_closed_scalar_history(
    cursor: ExactCallCursor<'_>, inputs: Vec<Rc<IntegerSet>>, result: ActualCallResult,
    histories: &std::cell::RefCell<CallableHistories<'_>>,
) -> Option<CallableHistoryCall> {
    let work = histories.borrow().work;
    let mut receipt_work = work.get();
    let tracker = histories.borrow();
    let rows = || cursor.returned.iter().flat_map(|returned|
        returned.state.0.iter().map(move |row| (returned.span, row)));
    // Every receipt must carry an original row's branch history, including
    // a typed arithmetic return computed from that very row.
    let result = match (result, inputs.as_slice()) {
        (ActualCallResult::EmptyScalar, [entry]) if cursor.roots.projected_history_prunes.is_some() => {
            if !partitioned_history_covers(&[], &cursor.roots.projected_history_prunes.as_ref()?.borrow(), entry, &mut receipt_work)? {
                return None;
            }
            work.set(receipt_work);
            CallableHistoryCall::ScalarPartitions(Vec::new(), Vec::new())
        }
        (ActualCallResult::PartitionedInteger(pieces), [entry]) => {
            if let Some(pruned) = &cursor.roots.projected_history_prunes {
                if !partitioned_history_covers(&pieces, &pruned.borrow(), entry, &mut receipt_work)? { return None; }
            } else if !unary_partitions_cover(&pieces, entry, &mut receipt_work)? { return None; }
            work.set(receipt_work);
            if cursor.unary_receipt_history.len() != pieces.len() { return None; }
            let steps = cursor.unary_receipt_history.iter().map(|&node| tracker.retained(node))
                .collect::<Option<Vec<_>>>()?;
            CallableHistoryCall::ScalarPartitions(pieces, steps)
        }
        (ActualCallResult::PartitionedIntegerPair(pair), [left, right]) => {
            let ordered=pair.pieces.iter().any(|piece|!piece.orders.is_empty());
            if ordered {
                // This destination can only be reached through the pure
                // terminal interpreter, which closes both branches of
                // each typed condition before publishing results.
                if !cursor.ordinary_pair_order_complete {return None;}
            } else if !covers_pair_inputs(&pair, [left, right], 1, &mut receipt_work)? { return None; }
            work.set(receipt_work);
            let steps = rows().zip(&pair.pieces).map(|((span, row), piece)| {
                tracker.charge(1)?;
                if span != piece.span || row.projected_from != piece.anchor
                    || !piece.inputs.iter().zip(&row.cells).all(|(input, cell)| Rc::ptr_eq(input, cell))
                { return None; }
                tracker.retained(row.callable_history)
            }).collect::<Option<Vec<_>>>()?;
            if steps.len() != pair.pieces.len() { return None; }
            CallableHistoryCall::ScalarPairPartitions(pair, steps)
        }
        _ => return None,
    };
    Some(result)
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
struct RuntimeFixedIndexObserver<'a, 'proof> {
    conditions: OrderedRootConditions<'a, true, true>,
    calls: &'a FunctionCallSites,
    discovered: &'proof std::cell::RefCell<HashMap<OccurrenceOrdinal, (&'a super::reference::CheckerOrdinaryScalarLocal, usize)>>,
}

#[cfg(feature = "internal-checker")]
impl<'a> ScopedAuthoredReturn<'a> for RuntimeFixedIndexObserver<'a, '_> {
    const ENABLED: bool = false;
    const ALLOW_ORDINARY_INTEGER_LOCALS: bool = true;
    const OBSERVE_RUNTIME_FIXED_INDEX: bool = true;

    fn allows_extended_scalar_locals(self) -> bool { true }

    fn at(
        self, _: &FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &ScalarType,
        _: &IntegerRoots<'_>, _: &IntegerInputs,
    ) -> Option<&'a BigInt> { None }

    fn split_unprepared(
        self, calls: &FunctionCallSites, slot: RootBranchSlot, roots: &IntegerRoots<'_>, path: IntegerInputs,
    ) -> Option<(IntegerInputs, IntegerInputs, Option<usize>)> {
        self.conditions.split_unprepared(calls, slot, roots, path)
    }

    fn prefer_legacy_root_compound(
        self, calls: &FunctionCallSites, block: BlockOrdinal, condition: OccurrenceOrdinal, roots: &IntegerRoots<'_>,
    ) -> bool {
        self.conditions.prefer_legacy_root_compound(calls, block, condition, roots)
    }

    fn observe_runtime_fixed_index(
        self, origin: &'a super::reference::CheckerOrdinaryScalarLocal, extent: usize,
    ) -> Option<()> {
        let shape = self.calls.fixed_index_read_shape(origin.source)?;
        let super::reference::CheckerOrdinaryScalarLocalKind::SnapshotRead {
            index: super::reference::CheckerSnapshotReadIndex::ArrayPath(steps), ..
        } = &origin.kind else { return None; };
        if !matches!(steps.as_ref(), [step]
            if step.length == extent && shape.extent == extent
                && matches!(step.offset, super::reference::CheckerSnapshotArrayOffset::Lexical(index) if index == shape.index))
        {
            return None;
        }
        if let Some((previous, length)) = self.discovered.borrow_mut().insert(origin.source, (origin, extent)) {
            if !std::ptr::eq(previous, origin) || length != extent { return None; }
        }
        Some(())
    }
}

/// In-run coverage for the exact immutable prepared function and access.
/// This cannot be serialized or rejoined by span. It is not a borrow result
/// or emission instruction. Until Build shares these prepared identities its
/// normal checked-access edge is retained.
#[cfg(feature = "internal-checker")]
#[allow(dead_code)]
pub(super) struct RuntimeFixedIndexEvidence<'a> {
    body: &'a FunctionCallSites,
    accesses: HashMap<OccurrenceOrdinal, (&'a super::reference::CheckerOrdinaryScalarLocal, usize)>,
}

#[cfg(feature = "internal-checker")]
#[allow(dead_code)]
impl RuntimeFixedIndexEvidence<'_> {
    pub(super) fn covers_read(&self, read: OccurrenceOrdinal, extent: usize) -> bool {
        self.accesses.get(&read).is_some_and(|&(_, length)| length == extent)
    }

    pub(super) fn authorizes(
        &self, calls: &FunctionCallSites, access: &super::reference::CheckerOrdinaryScalarLocal, extent: usize,
    ) -> bool {
        std::ptr::eq(calls, self.body) && self.accesses.get(&access.source).is_some_and(|&(seen, length)|
            std::ptr::eq(seen, access) && length == extent)
    }
}

#[cfg(feature = "internal-checker")]
pub(super) fn observe_runtime_fixed_indices<'a>(
    calls: &'a FunctionCallSites, body: &'a super::ScalarBlock,
) -> Option<RuntimeFixedIndexEvidence<'a>> {
    if body.unsafe_context || !calls.checker_fixed_index_analysis_frame() || !calls.call_occurrences.is_empty()
        || !calls.structure.checker_direct_targets.is_empty() || !calls.callable_escapes.is_empty()
        || !calls.structure.module_storage_uses.is_empty() || calls.contextual_formal().is_some()
        || !calls.checker_returns_unit()
    {
        return None;
    }
    let discovered = std::cell::RefCell::new(HashMap::new());
    let observer = RuntimeFixedIndexObserver { conditions: OrderedRootConditions(body, true), calls, discovered: &discovered };
    // Unrestricted typed arguments, no proof entry filter, no imported
    // summaries, erased requirements, captured state or effects.
    let mut failed = false;
    let (active, continuation) = collect_integer_requirement_failures_in_scope(
        calls, IntegerRequirementEntry::Arbitrary, None, false, false, &mut |_| failed = true, observer,
    )?;
    if failed || active || !matches!(continuation, IntegerRequirementContinuation::Feasible) { return None; }
    let accesses = discovered.into_inner();
    (!accesses.is_empty()).then_some(RuntimeFixedIndexEvidence { body: calls, accesses })
}

#[cfg(feature = "internal-checker")]
pub(super) fn collect_ordered_root_entry_equality<'a>(
    calls: &'a FunctionCallSites, body: &'a super::ScalarBlock, old: usize, predicate: Option<&IntegerPredicate>,
) -> Option<(bool, Vec<IntegerCheckFailure<'a>>, bool, Option<SymbolicLiteralFailure<'a>>)> {
    let parameters = &calls.boundary.parameters;
    let bindings = calls.boundary.checker_parameter_bindings.as_deref()?;
    if &parameters.get(old)?.ty != integer_tail_type(calls)? || parameters.len() > 2 {
        return None;
    }
    let guard = if let Some(predicate) = predicate {
        let axis = bindings.iter().position(|binding| binding == &predicate.binding)?;
        if parameters.get(axis)?.ty != predicate.ty {
            return None;
        }
        Some((axis, IntegerRelation::from_operator(&predicate.operator)?, &predicate.bound))
    } else {
        None
    };
    let observed = std::cell::RefCell::new((false, None));
    let scope = OrderedRootEntryEquality { conditions: OrderedRootConditions(body, false), old, guard, observed: &observed };
    let mut failures = Vec::new();
    let (active, _) = collect_integer_requirement_failures_in_scope(
        calls, IntegerRequirementEntry::Arbitrary, None, false, false, &mut |failure| failures.push(failure), scope,
    )?;
    let (returned, failure) = observed.into_inner();
    Some((active, failures, returned, failure))
}

#[cfg(feature = "internal-checker")]
pub(super) fn collect_ordered_root_literal_proof<'a, const TOTAL: bool>(
    calls: &'a FunctionCallSites, body: &'a super::ScalarBlock, relation: IntegerRelation, bound: &BigInt,
    predicate: Option<&IntegerPredicate>, entry_filter: Option<&[CheckerPredicate]>,
) -> Option<(bool, Vec<IntegerCheckFailure<'a>>, bool, Option<SymbolicLiteralFailure<'a>>)> {
    collect_ordered_root_literal_proof_with_imports::<TOTAL>(
        calls, body, OrderedReturnedGoal::Literal(relation, bound), predicate, entry_filter, &mut [], false,
    )
}

#[cfg(feature = "internal-checker")]
pub(super) fn collect_imported_root_literal_proof<'a>(
    calls: &'a FunctionCallSites, body: &'a super::ScalarBlock, relation: IntegerRelation, bound: &BigInt,
    entry_filter: &[CheckerPredicate], imports: &mut [Option<ImportedLocal<'a>>],
    qualified_conditional_return: bool,
) -> Option<(bool, Vec<IntegerCheckFailure<'a>>, bool, Option<SymbolicLiteralFailure<'a>>)> {
    collect_ordered_root_literal_proof_with_imports::<true>(
        calls, body, OrderedReturnedGoal::Literal(relation, bound), None, Some(entry_filter), imports, qualified_conditional_return,
    )
}

#[cfg(feature = "internal-checker")]
pub(super) fn collect_imported_root_entry_relationship<'a>(
    calls: &'a FunctionCallSites, body: &'a super::ScalarBlock,
    entry: usize, relation: IntegerRelation, expected: &IntegerAffineTransform,
    entry_filter: &[CheckerPredicate], imports: &mut [Option<ImportedLocal<'a>>],
    qualified_conditional_return: bool,
) -> Option<(bool, Vec<IntegerCheckFailure<'a>>, bool, Option<SymbolicLiteralFailure<'a>>)> {
    let input = calls.boundary.parameters.get(entry)?;
    if imports.is_empty() || &input.ty != integer_tail_type(calls)? { return None; }
    collect_ordered_root_literal_proof_with_imports::<true>(
        calls, body, OrderedReturnedGoal::Entry(entry, relation, expected), None, Some(entry_filter), imports, qualified_conditional_return,
    )
}

#[cfg(feature = "internal-checker")]
pub(super) fn collect_ordered_root_quantified_proof<'a>(
    calls: &'a FunctionCallSites, body: &'a super::ScalarBlock, goal: QuantifiedIntegerReturn<'_>,
    entry_filter: &[CheckerPredicate],
) -> Option<(bool, Vec<IntegerCheckFailure<'a>>, bool, Option<SymbolicLiteralFailure<'a>>)> {
    collect_ordered_root_literal_proof_with_imports::<true>(
        calls, body, OrderedReturnedGoal::Quantified(goal), None, Some(entry_filter), &mut [], false,
    )
}

#[cfg(feature = "internal-checker")]
fn collect_ordered_root_literal_proof_with_imports<'a, const TOTAL: bool>(
    calls: &'a FunctionCallSites, body: &'a super::ScalarBlock, goal: OrderedReturnedGoal<'_>,
    predicate: Option<&IntegerPredicate>, entry_filter: Option<&[CheckerPredicate]>,
    imports: &mut [Option<ImportedLocal<'a>>], qualified_conditional_return: bool,
) -> Option<(bool, Vec<IntegerCheckFailure<'a>>, bool, Option<SymbolicLiteralFailure<'a>>)> {
    let bounds;
    let guard = if let Some(predicate) = predicate {
        let OrderedReturnedGoal::Literal(relation, bound) = goal else { return None; };
        let bindings = calls.boundary.checker_parameter_bindings.as_deref()?;
        let axis = bindings.iter().position(|binding| binding == &predicate.binding)?;
        let parameter = calls.boundary.parameters.get(axis)?;
        if parameter.ty != predicate.ty {
            return None;
        }
        let relation_when = IntegerRelation::from_operator(&predicate.operator)?;
        bounds = super::typecheck::integer_bounds(&parameter.ty)?;
        let (min, max) = &bounds;
        if &predicate.bound < min || &predicate.bound > max {
            return None;
        }
        let nonfailure = if integer_tail_type(calls)? == &parameter.ty {
            if bound < min || bound > max {
                return None;
            }
            Some(IntegerCutUnion::new((relation_when.complement(), &predicate.bound), (relation, bound), (min, max)))
        } else {
            None
        };
        Some(LiteralGuardAtReturn { axis, relation: relation_when, bound: &predicate.bound, nonfailure })
    } else {
        None
    };
    let (imported_binding, imported_relation_work) = if imports.is_empty() {
        (None, matches!(goal, OrderedReturnedGoal::Quantified(_)).then(|| std::cell::RefCell::new(0)))
    } else {
        // Each exact typed import is consumed once in source order. The
        // final import supplies the observation binding, not a work ceiling.
        if imports.iter().any(Option::is_none) { return None; }
        let last = imports.last()?.as_ref()?;
        let relational = matches!(last.values, ImportedIntegerValues::Shared {
            result: ImportedVerifiedReturn::EntryAlias(_) | ImportedVerifiedReturn::EntryAffine { .. }
                | ImportedVerifiedReturn::UnaryPartitions(_), ..
        });
        let binding = &calls.structure.checker_integer_call_locals.get(&(calls.structure.root, last.position))?.binding;
        (Some(binding), (relational || matches!(goal, OrderedReturnedGoal::Entry(..))).then(|| std::cell::RefCell::new(0)))
    };
    let observed = std::cell::RefCell::new((false, None));
    let mut failures = Vec::new();
    let mut sink = |failure| failures.push(failure);
    let scope = OrderedRootLiteralProof::<TOTAL> {
        conditions: OrderedRootConditions(body, false), goal, guard: guard.as_ref(), imported_binding, qualified_conditional_return,
        imported_relation_work: imported_relation_work.as_ref(), observed: &observed,
    };
    let active = if TOTAL {
        let mut collected = IntegerFailureCollection {
            continuation: IntegerRequirementContinuation::Empty, projected: None, allow_projected_calls: false, allow_contextual_local_transfers: false, sink: &mut sink,
        };
        let coverage = if imports.is_empty() {
            run_integer_callable::<false, true, _>(
                calls, integer_tail_type(calls), entry_filter, None, &mut [], None, None, Some(&mut collected), false, scope,
            )
        } else {
            run_integer_callable::<true, true, _>(
                calls, integer_tail_type(calls), entry_filter, None, imports, None, None, Some(&mut collected), false, scope,
            )
        };
        match coverage?.ok()? {
            ProofCoverage::Applicable(active) => active,
            ProofCoverage::NoApplicableInputs => false,
        }
    } else {
        collect_integer_requirement_failures_in_scope(
            calls, IntegerRequirementEntry::Arbitrary, None, false, false, &mut sink, scope,
        )?.0
    };
    let (returned, failure) = observed.into_inner();
    Some((active, failures, returned, failure))
}

#[cfg(feature = "internal-checker")]
pub(super) fn collect_ordered_root_literal_proofs<'a, const STEP_FIRST: bool>(
    calls: &'a FunctionCallSites, body: &'a super::ScalarBlock,
    checks: &mut [SymbolicLiteralCheck<'_, 'a>],
) -> Option<(bool, Vec<IntegerCheckFailure<'a>>, bool)> {
    let observed = std::cell::RefCell::new(BatchedLiteralEvidence { returned: false, work: 0, pending: checks.len(), checks });
    let mut failures = Vec::new();
    let mut sink = |failure| failures.push(failure);
    let (active, _) = collect_integer_requirement_failures_in_scope(
        calls, IntegerRequirementEntry::Arbitrary, None, false, false, &mut sink,
        OrderedRootLiteralProofs::<STEP_FIRST, false> { conditions: OrderedRootConditions(body, false), observed: &observed },
    )?;
    Some((active, failures, observed.into_inner().returned))
}

#[cfg(feature = "internal-checker")]
pub(super) fn collect_pure_affine_literal_proofs<'a>(
    calls: &'a FunctionCallSites, body: &'a super::ScalarBlock,
    filter: &[CheckerPredicate], checks: &mut [SymbolicLiteralCheck<'_, 'a>],
) -> Option<bool> {
    collect_closed_literal_proofs(calls, body, integer_tail_type(calls)?, filter, checks)
}

#[cfg(feature = "internal-checker")]
pub(super) fn collect_closed_literal_proofs<'a>(
    calls: &'a FunctionCallSites, body: &'a super::ScalarBlock, expected: &ScalarType,
    filter: &[CheckerPredicate], checks: &mut [SymbolicLiteralCheck<'_, 'a>],
) -> Option<bool> {
    let tail = closed_literal_tail_type(calls, expected)?;
    let observed = std::cell::RefCell::new(BatchedLiteralEvidence { returned: false, work: 0, pending: checks.len(), checks });
    let mut sink = |_| {};
    let mut collected = IntegerFailureCollection {
        continuation: IntegerRequirementContinuation::Empty, projected: None, allow_projected_calls: false,
        allow_contextual_local_transfers: false, sink: &mut sink,
    };
    // This caller admitted a pure producer before entering the shared
    // filter, so evaluation cannot hide an obligation outside the filter.
    run_integer_callable::<false, true, _>(
        calls, Some(tail), Some(filter), None, &mut [], None, None, Some(&mut collected), false,
        OrderedRootLiteralProofs::<false, true> { conditions: OrderedRootConditions(body, false), observed: &observed },
    )?.ok()?;
    Some(observed.into_inner().returned)
}

#[cfg(feature = "internal-checker")]
pub(super) fn collect_ordered_root_multiple_proof<'a, 'check, 'bound>(
    calls: &'a FunctionCallSites, body: &'a super::ScalarBlock, select_witness: &'check mut SymbolicProofSelect<'bound>,
) -> Option<(bool, Vec<IntegerCheckFailure<'a>>, bool, Option<SymbolicLiteralFailure<'a>>)> {
    let observed = std::cell::RefCell::new(MultipleProofEvidence { select_witness, returned: false, failure: None });
    let mut failures = Vec::new();
    let mut sink = |failure| failures.push(failure);
    let (active, _) = collect_integer_requirement_failures_in_scope(
        calls, IntegerRequirementEntry::Arbitrary, None, false, false, &mut sink,
        OrderedRootMultipleProof { conditions: OrderedRootConditions(body, false), observed: &observed },
    )?;
    let observed = observed.into_inner();
    Some((active, failures, observed.returned, observed.failure))
}

fn collect_integer_requirement_failures_in_scope<'a, Scoped: ScopedAuthoredReturn<'a>>(
    calls: &'a FunctionCallSites,
    entry: IntegerRequirementEntry<'_>,
    handle_call: Option<&mut ActualCallHandler<'a, '_>>,
    allow_projected_calls: bool,
    allow_contextual_local_transfers: bool,
    sink: &mut dyn FnMut(IntegerCheckFailure<'a>),
    scope: Scoped,
) -> Option<(bool, IntegerRequirementContinuation)> {
    #[cfg(feature = "internal-checker")]
    let ordinary = Scoped::ALLOW_ORDINARY_INTEGER_LOCALS;
    #[cfg(not(feature = "internal-checker"))]
    let ordinary = false;
    let (tail, exact, projected) = match entry {
        IntegerRequirementEntry::Arbitrary => {
            #[cfg(feature = "internal-checker")]
            if scope.discards_closed_float_output() {
                let ([result], [output]) = (calls.boundary.results.as_slice(), calls.boundary.root_outputs.as_slice()) else {
                    return None;
                };
                if result.ty != output.ty || !matches!(result.ty, ScalarType::F32 | ScalarType::F64) { return None; }
                // The canonical tail is still walked; only the literal result is unused.
                return if handle_call.is_some() || allow_projected_calls || allow_contextual_local_transfers { None }
                    else { collect_closed_float_requirements(calls, &result.ty, sink, scope) };
            }
            (ordinary_tail_type(calls, ordinary), None, None)
        },
        IntegerRequirementEntry::Exact(arguments) => (None, Some(arguments), None),
        IntegerRequirementEntry::Projected { slot, values, fixed } => {
            let row = match (slot, fixed) {
                (0, None) => vec![values],
                (0, Some(fixed)) => vec![values, Rc::new(IntegerSet::singleton(fixed))],
                (1, Some(fixed)) => vec![Rc::new(IntegerSet::singleton(fixed)), values],
                _ => return None,
            };
            (None, None, Some((slot, IntegerRow::new(row))))
        }
    };
    let mut collected = IntegerFailureCollection {
        continuation: IntegerRequirementContinuation::Empty, projected, allow_projected_calls, allow_contextual_local_transfers, sink,
    };
    let ProofCoverage::Applicable(active) = run_integer_callable::<false, true, _>(
        calls, tail, None, None, &mut [], exact, handle_call, Some(&mut collected), false, scope,
    )?.ok()? else { return None; };
    Some((active, collected.continuation))
}

#[cfg(feature = "internal-checker")]
fn collect_closed_float_requirements<'a, Scoped: ScopedAuthoredReturn<'a>>(
    calls: &'a FunctionCallSites, result: &'a ScalarType, sink: &mut dyn FnMut(IntegerCheckFailure<'a>), scope: Scoped,
) -> Option<(bool, IntegerRequirementContinuation)> {
    // Dormant roots have no receiving call. Walk every reachable guard and
    // directive as usual; only the authenticated literal result is irrelevant.
    let mut collection = IntegerFailureCollection {
        continuation: IntegerRequirementContinuation::Empty, projected: None, allow_projected_calls: false,
        allow_contextual_local_transfers: false, sink,
    };
    let ProofCoverage::Applicable(active) = run_integer_callable::<false, true, _>(
        calls, Some(result), None, None, &mut [], None, None, Some(&mut collection), false, scope,
    )?.ok()? else { return None; };
    Some((active, collection.continuation))
}

pub(super) type ExactIntegerArgument<'a> = (&'a ScalarType, &'a BigInt);

pub(super) fn exact_typed_call_argument_at<'a>(
    structure: &'a OccurrenceStructure, call: OccurrenceOrdinal, slot: usize, allow_bool: bool,
    lexical: impl FnOnce(OccurrenceOrdinal, &ScalarType) -> Option<&'a BigInt>,
) -> Option<ExactIntegerArgument<'a>> {
    exact_call_argument_in(structure, call, slot, allow_bool, false, lexical)
}

#[cfg(feature = "internal-checker")]
pub(super) fn exact_named_character_argument_at<'a>(
    structure: &'a OccurrenceStructure, call: OccurrenceOrdinal,
    lexical: impl FnOnce(OccurrenceOrdinal, &ScalarType) -> Option<&'a BigInt>,
) -> Option<ExactIntegerArgument<'a>> {
    exact_call_argument_in(structure, call, 0, true, true, lexical)
}

fn exact_call_argument_in<'a>(
    structure: &'a OccurrenceStructure, call: OccurrenceOrdinal, slot: usize, allow_bool: bool, allow_char: bool,
    lexical: impl FnOnce(OccurrenceOrdinal, &ScalarType) -> Option<&'a BigInt>,
) -> Option<ExactIntegerArgument<'a>> {
    let (argument, ty) = checked_scalar_call_argument_at(structure, call, slot, allow_bool, allow_char)?;
    let value = scalar_call_literal(structure, argument, ty, allow_bool).or_else(|| lexical(argument, ty))?;
    Some((ty, value))
}

fn checked_scalar_call_argument_at(
    structure: &OccurrenceStructure, call: OccurrenceOrdinal, slot: usize, allow_bool: bool, allow_char: bool,
) -> Option<(OccurrenceOrdinal, &ScalarType)> {
    let OccurrenceNode::Expression(argument) = structure.edges.get(&(
        OccurrenceParent::Expression(call), OccurrenceEdge::CallArgument(slot),
    ))? else {
        return None;
    };
    let ty = structure.checked_types.expressions.get(argument)?;
    (is_integer_type(ty) || (allow_bool && *ty == ScalarType::Bool)
        || (allow_char && *ty == ScalarType::Char)).then_some((*argument, ty))
}

fn scalar_call_literal<'a>(structure: &'a OccurrenceStructure, argument: OccurrenceOrdinal, ty: &ScalarType, ordinary: bool)
    -> Option<&'a BigInt>
{
    #[cfg(feature = "internal-checker")]
    if matches!(*ty, ScalarType::Bool | ScalarType::Char) {
        return structure.checker_ordinary_literal_atoms.get(&argument);
    }
    let common = structure.checker_integer_literals.get(&argument);
    #[cfg(feature = "internal-checker")]
    if ordinary && common.is_none() {
        return structure.checker_ordinary_call_integer_literals.get(&argument);
    }
    #[cfg(not(feature = "internal-checker"))]
    let _ = (ty, ordinary);
    common
}

fn ordinary_parameter_set(ty: &ScalarType, allow_bool: bool) -> Option<IntegerSet> {
    #[cfg(feature = "internal-checker")]
    if allow_bool && *ty == ScalarType::Bool {
        return Some(IntegerSet::ordinary_bool_domain());
    }
    #[cfg(not(feature = "internal-checker"))]
    let _ = allow_bool;
    IntegerSet::from_type(ty)
}

#[cfg(feature = "internal-checker")]
pub(super) fn named_exact_mixed_pair<T>(parameters: &[T], ty: impl Fn(&T) -> &ScalarType) -> bool {
    matches!(parameters, [first, second] if matches!((ty(first), ty(second)),
        (ScalarType::Bool, integer) | (integer, ScalarType::Bool) if is_integer_type(integer)))
}

#[cfg(feature = "internal-checker")]
pub(super) fn named_stack_parameters(parameters: &[ScalarType]) -> bool {
    (matches!(parameters, [_] | [_, _]) && parameters.iter().all(is_integer_type))
        || named_exact_mixed_pair(parameters, |ty| ty)
}

#[cfg(feature = "internal-checker")]
pub(super) fn named_nested_scalar_parameters(parameters: &[ScalarType], result: &ScalarType) -> bool {
    if *result == ScalarType::Unit {
        return matches!(parameters, [] | [_] | [_, _]) && parameters.iter().all(is_integer_type);
    }
    if *result == ScalarType::Bool && matches!(parameters, [] | [ScalarType::Bool]) { return true; }
    (is_integer_type(result) || *result == ScalarType::Bool) && named_stack_parameters(parameters)
}

pub(super) enum ActualCallResult {
    Unit,
    EmptyUnit,
    #[cfg(feature = "internal-checker")]
    ContextualUnit { entry: BigInt, exit: BigInt },
    ProjectedUnit(Rc<IntegerSet>),
    ProjectedUnitPair(ProjectedUnitPair),
    Integer(BigInt),
    #[cfg(feature = "internal-checker")]
    FixedArray(Vec<BigInt>),
    #[cfg(feature = "internal-checker")]
    ResultPair([BigInt; 2]),
    #[cfg(feature = "internal-checker")]
    ResultVector(Vec<BigInt>),
    #[cfg(feature = "internal-checker")]
    EmptyScalar,
    PartitionedInteger(Vec<IntegerReturnPartition>),
    PartitionedIntegerPair(ProjectedIntegerPair),
    #[cfg(feature = "internal-checker")]
    Product(ProductReceipt),
}

pub(super) struct ProjectedUnitPair {
    caller_axes: [usize; 2],
    survivors: IntegerInputs,
}

pub(super) struct ProjectedIntegerPair {
    caller_axes: [usize; 2],
    pieces: Vec<IntegerPairReturnPartition>,
}

#[cfg(feature = "internal-checker")]
impl ProjectedIntegerPair {
    pub(super) fn exact_result_image(&self, work: &mut usize) -> Option<IntegerSet> {
        let intervals = self.pieces.iter().try_fold(0usize, |count, piece| {
            if piece.anchor != 0 { return None; }
            let selected = match &piece.output {
                IntegerPairPartitionOutput::Singleton(set) => set,
                IntegerPairPartitionOutput::InputAlias(axis) | IntegerPairPartitionOutput::InputAffine(axis, _) =>
                    piece.inputs.get(*axis)?,
            };
            count.checked_add(selected.interval_count())
        })?;
        let depth = (usize::BITS - intervals.leading_zeros()) as usize;
        charge_call_work(work, self.pieces.len().saturating_add(intervals.saturating_mul(depth.saturating_add(3))))?;
        let images = self.pieces.iter().map(|piece| match &piece.output {
            IntegerPairPartitionOutput::Singleton(set) => set.as_ref().clone(),
            IntegerPairPartitionOutput::InputAlias(axis) => piece.inputs[*axis].as_ref().clone(),
            IntegerPairPartitionOutput::InputAffine(axis, transform) => transform.apply(&piece.inputs[*axis], false),
        }).collect::<Vec<_>>();
        Some(IntegerSet::union(images.iter()))
    }
}

struct IntegerPairReturnPartition {
    #[cfg(feature = "internal-checker")]
    orders: Vec<difference_bounds::Arc>,
    #[cfg(feature = "internal-checker")]
    span: super::ByteSpan,
    anchor: usize,
    inputs: [Rc<IntegerSet>; 2],
    output: IntegerPairPartitionOutput,
}

enum ComputedIntegerReturn {
    #[cfg(feature = "internal-checker")]
    Exact(BigInt),
    Projected(IntegerReturnPartition, Option<usize>),
    Pair(IntegerPairReturnPartition),
    #[cfg(feature = "internal-checker")]
    Product(ProductPiece),
}

#[cfg(feature = "internal-checker")]
mod independent_product;
#[cfg(feature = "internal-checker")]
pub(super) use independent_product::{ArgumentSource, ProductComposition, ProductPiece, ProductReceipt};

#[derive(Clone)]
enum IntegerPairPartitionOutput {
    Singleton(Rc<IntegerSet>),
    InputAlias(usize),
    InputAffine(usize, Rc<IntegerAffineTransform>),
}

pub(super) use super::analysis_budget::{charge_call_work, MAX_ACTUAL_CALL_DEPTH};
#[cfg(test)]
pub(super) use super::analysis_budget::FORMER_TRANSFER_CEILING;

#[derive(Debug, PartialEq, Eq)]
pub(super) struct IntegerReturnPartition {
    span: super::ByteSpan,
    input: Rc<IntegerSet>,
    output: IntegerPartitionOutput,
}

#[derive(Debug, PartialEq, Eq)]
enum IntegerPartitionOutput {
    Singleton(Rc<IntegerSet>),
    InputAlias,
    InputAffine(Rc<IntegerAffineTransform>),
}

// A local scalar view of one reached symbolic input. Every view keeps
// the original input partition, so refining a returned value can refine
// another view of that same activation, but never a separate ABI call.
#[cfg(feature = "internal-checker")]
#[derive(Debug)]
pub(super) struct InitializerIntegerView {
    domain: Rc<std::cell::RefCell<IntegerSet>>,
    pieces: Vec<IntegerReturnPartition>,
}

#[cfg(feature = "internal-checker")]
impl PartialEq for InitializerIntegerView {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.domain, &other.domain) && self.pieces == other.pieces
    }
}

#[cfg(feature = "internal-checker")]
impl Eq for InitializerIntegerView {}

#[cfg(feature = "internal-checker")]
impl InitializerIntegerView {
    pub(super) fn external(domain: IntegerSet, span: super::ByteSpan) -> Self {
        Self {
            domain: Rc::new(std::cell::RefCell::new(domain.clone())),
            pieces: vec![IntegerReturnPartition {
                span, input: Rc::new(domain), output: IntegerPartitionOutput::InputAlias,
            }],
        }
    }

    pub(super) fn current_output(&self) -> IntegerSet {
        let domain = self.domain.borrow();
        let images = self.pieces.iter().filter_map(|piece| {
            let retained = intersect_initializer_domain(&piece.input, &domain)?;
            Some(initializer_image(&piece.output, &retained))
        }).collect::<Vec<_>>();
        IntegerSet::union(images.iter())
    }

    pub(super) fn returned(&self, returned: ActualCallResult) -> Option<Self> {
        let ActualCallResult::PartitionedInteger(returned) = returned else { return None; };
        let domain = self.domain.borrow();
        let mut pieces = Vec::new();
        for source in &self.pieces {
            let Some(live) = intersect_initializer_domain(&source.input, &domain) else { continue; };
            for result in &returned {
                let input = match &source.output {
                    IntegerPartitionOutput::Singleton(value) => {
                        let Some(value) = value.singleton_value() else { return None; };
                        if !result.input.contains(value) { continue; }
                        live.clone()
                    }
                    IntegerPartitionOutput::InputAlias => {
                        let Some(input) = intersect_initializer_domain(&live, &result.input) else { continue; };
                        input
                    }
                    IntegerPartitionOutput::InputAffine(transform) => {
                        let Some(input) = intersect_initializer_domain(&live, &transform.apply(&result.input, true))
                            else { continue; };
                        input
                    }
                };
                let output = match (&source.output, &result.output) {
                    (_, IntegerPartitionOutput::Singleton(value)) => IntegerPartitionOutput::Singleton(Rc::clone(value)),
                    (IntegerPartitionOutput::Singleton(value), output) => {
                        IntegerPartitionOutput::Singleton(Rc::new(initializer_image(output, value)))
                    }
                    (IntegerPartitionOutput::InputAlias, IntegerPartitionOutput::InputAlias) => IntegerPartitionOutput::InputAlias,
                    (IntegerPartitionOutput::InputAffine(transform), IntegerPartitionOutput::InputAlias)
                    | (IntegerPartitionOutput::InputAlias, IntegerPartitionOutput::InputAffine(transform)) =>
                        IntegerPartitionOutput::InputAffine(Rc::clone(transform)),
                    (IntegerPartitionOutput::InputAffine(inner), IntegerPartitionOutput::InputAffine(outer)) =>
                        IntegerPartitionOutput::InputAffine(Rc::new(outer.compose(inner))),
                };
                pieces.push(IntegerReturnPartition { span: result.span, input: Rc::new(input), output });
            }
        }
        let coverage = IntegerSet::union(pieces.iter().map(|piece| piece.input.as_ref()));
        domain.is_subset_of(&coverage).then(|| Self { domain: Rc::clone(&self.domain), pieces })
    }

    pub(super) fn partition(&self, relation: IntegerRelation, bound: &BigInt) -> Option<(IntegerSet, Option<BigInt>)> {
        let domain = self.domain.borrow();
        let mut accepted = Vec::new();
        let mut witness = None;
        for piece in &self.pieces {
            let Some(live) = intersect_initializer_domain(&piece.input, &domain) else { continue; };
            let (passing, failing) = match &piece.output {
                IntegerPartitionOutput::Singleton(value) => {
                    if relation.accepts(value.singleton_value()?.cmp(bound)) {
                        (live, IntegerSet::default())
                    } else {
                        (IntegerSet::default(), live)
                    }
                }
                IntegerPartitionOutput::InputAlias => live.split_relation(relation, bound),
                IntegerPartitionOutput::InputAffine(transform) => {
                    let (relation, bound) = transform.pull_back_cut(relation, bound);
                    live.split_relation(relation, &bound)
                }
            };
            accepted.push(passing);
            if witness.is_none() {
                witness = initializer_image(&piece.output, &failing).into_extremum(true);
            }
        }
        Some((IntegerSet::union(accepted.iter()), witness))
    }

    pub(super) fn retain_input(&self, accepted: IntegerSet) {
        *self.domain.borrow_mut() = accepted;
    }
}

#[cfg(feature = "internal-checker")]
fn intersect_initializer_domain(left: &IntegerSet, right: &IntegerSet) -> Option<IntegerSet> {
    match left.intersection(right) {
        IntegerIntersection::Unchanged => Some(left.clone()),
        IntegerIntersection::Changed(domain) => Some(domain),
        IntegerIntersection::Empty => None,
    }
}

/// Each partition is either constant or a unit affine image of its
/// finite input intervals, so the image is exact without enumeration.
#[cfg(feature = "internal-checker")]
pub(super) fn exact_unary_result_image(
    pieces: &[IntegerReturnPartition], work: &mut usize,
) -> Option<IntegerSet> {
    let intervals = pieces.iter().fold(0usize, |count, piece|
        count.saturating_add(piece.input.interval_count()));
    let depth = (usize::BITS - intervals.leading_zeros()) as usize;
    charge_call_work(work, pieces.len().saturating_add(intervals.saturating_mul(depth.saturating_add(3))))?;
    let images: Vec<_> = pieces.iter().map(|piece| initializer_image(&piece.output, &piece.input)).collect();
    Some(IntegerSet::union(images.iter()))
}

#[cfg(feature = "internal-checker")]
fn initializer_image(output: &IntegerPartitionOutput, domain: &IntegerSet) -> IntegerSet {
    if domain.is_empty() { return IntegerSet::default(); }
    match output {
        IntegerPartitionOutput::Singleton(value) => value.as_ref().clone(),
        IntegerPartitionOutput::InputAlias => domain.clone(),
        IntegerPartitionOutput::InputAffine(transform) => transform.apply(domain, false),
    }
}

#[cfg(feature = "internal-checker")]
pub(super) struct PartitionedCallProof<'a> {
    pub(super) applicable: bool,
    pub(super) covers_guard: bool,
    pub(super) failure: Option<SymbolicLiteralFailure<'a>>,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
pub(super) enum PartitionedProofGoal<'a> {
    Literal(IntegerRelation, &'a BigInt),
    EntryEquality(usize),
    EntryAffineComparison { slot: usize, transform: &'a Rc<IntegerAffineTransform>, relation: IntegerRelation },
}

#[cfg(feature = "internal-checker")]
pub(super) fn covers_all_named_pair_inputs(
    returned: &ActualCallResult, full: &[IntegerSet; 2], work: &mut usize,
) -> Option<bool> {
    let ActualCallResult::PartitionedIntegerPair(pair) = returned else { return None; };
    if pair.caller_axes != [0, 1] { return None; }
    covers_pair_inputs(pair, [&full[0], &full[1]], 0, work)
}

#[cfg(feature = "internal-checker")]
fn covers_pair_inputs(pair: &ProjectedIntegerPair, full: [&IntegerSet; 2], anchor: usize, work: &mut usize) -> Option<bool> {
    if pair.caller_axes != [0, 1] || full.iter().any(|axis| axis.is_empty()) { return None; }

    #[derive(Clone, Copy)]
    enum Event {
        Domain(bool),
        Piece { slot: usize, enter: bool },
    }

    #[derive(Default, Clone)]
    struct Node {
        count: usize,
        all_required_covered: bool,
    }

    fn initialize(tree: &mut [Node], id: usize, range: std::ops::Range<usize>, needed: &[bool]) -> Option<()> {
        if range.end.checked_sub(range.start)? == 1 {
            tree.get_mut(id)?.all_required_covered = !needed[range.start];
        } else {
            let mid = range.start + (range.end - range.start) / 2;
            let left = id.checked_mul(2)?;
            let right = left.checked_add(1)?;
            initialize(tree, left, range.start..mid, needed)?;
            initialize(tree, right, mid..range.end, needed)?;
            tree.get_mut(id)?.all_required_covered =
                tree.get(left)?.all_required_covered && tree.get(right)?.all_required_covered;
        }
        Some(())
    }

    fn shift(tree: &mut [Node], id: usize, range: std::ops::Range<usize>,
        affected: &std::ops::Range<usize>, enter: bool, needed: &[bool], work: &mut usize) -> Option<()> {
        charge_call_work(work, 1)?;
        if range.start >= affected.start && range.end <= affected.end {
            let node = tree.get_mut(id)?;
            node.count = if enter { node.count.checked_add(1)? } else { node.count.checked_sub(1)? };
        } else {
            let mid = range.start + (range.end - range.start) / 2;
            let left = id.checked_mul(2)?;
            if affected.start < mid { shift(tree, left, range.start..mid, affected, enter, needed, work)?; }
            if affected.end > mid { shift(tree, left.checked_add(1)?, mid..range.end, affected, enter, needed, work)?; }
        }
        let covered = if range.end - range.start == 1 {
            !needed[range.start]
        } else {
            let left = id.checked_mul(2)?;
            tree.get(left)?.all_required_covered && tree.get(left.checked_add(1)?)?.all_required_covered
        };
        let node = tree.get_mut(id)?;
        node.all_required_covered = node.count != 0 || covered;
        Some(())
    }

    let mut y_cuts = Vec::new();
    let mut events = Vec::new();
    for (lower, upper) in full[1].intervals() {
        y_cuts.push(lower.clone()); y_cuts.push(upper + 1);
    }
    for (lower, upper) in full[0].intervals() {
        events.push((lower.clone(), Event::Domain(true)));
        events.push((upper + 1, Event::Domain(false)));
    }
    for (slot, piece) in pair.pieces.iter().enumerate() {
        if piece.anchor != anchor { return None; }
        for (lower, upper) in piece.inputs[0].intervals() {
            if !full[0].covers_closed(lower, upper) { return None; }
            events.push((lower.clone(), Event::Piece { slot, enter: true }));
            events.push((upper + 1, Event::Piece { slot, enter: false }));
        }
        for (lower, upper) in piece.inputs[1].intervals() {
            if !full[1].covers_closed(lower, upper) { return None; }
            y_cuts.push(lower.clone()); y_cuts.push(upper + 1);
        }
    }
    let sort_work = |count: usize| count.saturating_mul((usize::BITS - count.leading_zeros()) as usize);
    charge_call_work(work, sort_work(y_cuts.len()).saturating_add(sort_work(events.len())))?;
    y_cuts.sort_unstable(); y_cuts.dedup();
    events.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));
    let compressed = |point: &BigInt| y_cuts.binary_search(point).ok();

    let leaves = y_cuts.len().checked_sub(1)?;
    let whole = 0..leaves;
    let mut needed = vec![false; leaves];
    for (lower, upper) in full[1].intervals() {
        needed.get_mut(compressed(lower)?..compressed(&(upper + 1))?)?.fill(true);
    }
    let mut y_ranges = Vec::with_capacity(pair.pieces.len());
    for piece in &pair.pieces {
        y_ranges.push(piece.inputs[1].intervals().map(|(lower, upper)| {
            Some(compressed(lower)?..compressed(&(upper + 1))?)
        }).collect::<Option<Vec<_>>>()?);
    }
    let mut tree = vec![Node::default(); leaves.checked_mul(4)?];
    initialize(&mut tree, 1, whole.clone(), &needed)?;
    charge_call_work(work, tree.len())?;

    let mut in_domain = 0usize;
    let mut at = 0;
    while let Some((cut, _)) = events.get(at) {
        // The active set covers exactly [previous_cut, cut). End/start
        // changes at this cut must settle before examining the next slab.
        if in_domain != 0 && !tree.get(1)?.all_required_covered { return Some(false); }
        let mut end = at;
        while let Some((_, event)) = events.get(end).filter(|(position, _)| position == cut) {
            charge_call_work(work, 1)?;
            match event {
                Event::Domain(inside) => {
                    in_domain = if *inside { in_domain.checked_add(1)? } else { in_domain.checked_sub(1)? };
                }
                Event::Piece { slot, enter } => {
                    for affected in y_ranges.get(*slot)? {
                        shift(&mut tree, 1, whole.clone(), affected, *enter, &needed, work)?;
                    }
                }
            }
            end += 1;
        }
        at = end;
    }
    (in_domain == 0).then_some(true)
}

// Prove that exact rectangular return lanes cover the original independent
// argument product. Keep a stack of uncovered products, not scalar samples.
// A rectangle subtraction produces disjoint slabs distinguished by the first
// axis outside that rectangle; the intersection itself is covered.
#[cfg(feature = "internal-checker")]
pub(super) fn covers_independent_integer_product(
    full: &[Rc<IntegerSet>], pieces: impl IntoIterator<Item = impl AsRef<[Rc<IntegerSet>]>>, work: &mut usize,
) -> Option<bool> {
    if full.is_empty() || full.iter().any(|cell| cell.is_empty()) { return None; }
    let mut missing = vec![full.to_vec()];
    for patch in pieces {
        let patch = patch.as_ref();
        if patch.len() != full.len() { return None; }
        let mut complement = Vec::with_capacity(patch.len());
        for (cell, domain) in patch.iter().zip(full) {
            charge_call_work(work, cell.interval_count().saturating_add(domain.interval_count()).saturating_add(1))?;
            if cell.is_empty() || !cell.is_subset_of(domain) { return None; }
            let (first, last) = domain.extremes()?;
            let mut gaps = Vec::new();
            let mut next = first.clone();
            for (lo, hi) in cell.intervals() {
                if &next < lo { gaps.push(IntegerSet::closed_interval(next, lo - 1u8)?); }
                next = hi + 1u8;
            }
            if &next <= last { gaps.push(IntegerSet::closed_interval(next, last.clone())?); }
            complement.push(IntegerSet::union(gaps.iter()));
        }
        let mut next = Vec::new();
        for mut rectangle in missing {
            let mut kept = Vec::with_capacity(full.len());
            for (original, covered) in rectangle.iter().zip(patch) {
                charge_call_work(work, original.interval_count().saturating_add(covered.interval_count()).saturating_add(1))?;
                match original.intersection(covered) {
                    IntegerIntersection::Empty => break,
                    IntegerIntersection::Unchanged => kept.push(Rc::clone(original)),
                    IntegerIntersection::Changed(common) => kept.push(Rc::new(common)),
                }
            }
            if kept.len() != full.len() { next.push(rectangle); continue; }
            for (axis, (common, outside)) in kept.into_iter().zip(&complement).enumerate() {
                charge_call_work(work, rectangle[axis].interval_count().saturating_add(outside.interval_count()).saturating_add(1))?;
                let remaining = match rectangle[axis].intersection(outside) {
                    IntegerIntersection::Empty => None,
                    IntegerIntersection::Unchanged => return None,
                    IntegerIntersection::Changed(remaining) => Some(Rc::new(remaining)),
                };
                if let Some(remaining) = remaining {
                    charge_call_work(work, rectangle.len())?;
                    let mut slab = rectangle.clone();
                    slab[axis] = remaining;
                    next.push(slab);
                }
                rectangle[axis] = common;
            }
        }
        missing = next;
    }
    Some(missing.is_empty())
}

#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn independent_integer_product_coverage_never_confuses_projection_with_joint_coverage() {
    let zero = Rc::new(IntegerSet::singleton(&BigInt::from(0u8)));
    let one = Rc::new(IntegerSet::singleton(&BigInt::from(1u8)));
    let both = Rc::new(IntegerSet::union([zero.as_ref(), one.as_ref()]));
    let full = vec![Rc::clone(&both); 3];
    let diagonal = vec![vec![Rc::clone(&zero); 3], vec![Rc::clone(&one); 3]];
    assert_eq!(covers_independent_integer_product(&full, &diagonal, &mut 0), Some(false));
    let slices = vec![
        vec![Rc::clone(&zero), Rc::clone(&both), Rc::clone(&both)],
        vec![Rc::clone(&one), Rc::clone(&zero), Rc::clone(&both)],
        vec![Rc::clone(&one), Rc::clone(&one), Rc::clone(&zero)],
        vec![Rc::clone(&one), Rc::clone(&one), Rc::clone(&one)],
    ];
    assert_eq!(covers_independent_integer_product(&full, &slices[..3], &mut 0), Some(false));
    assert_eq!(covers_independent_integer_product(&full, &slices, &mut 0), Some(true));
}

#[cfg(feature = "internal-checker")]
pub(super) fn covers_all_named_mixed_pair_inputs(
    returned: &ActualCallResult, bool_axis: usize, full_integer: &IntegerSet, work: &mut usize,
) -> Option<bool> {
    let ActualCallResult::PartitionedIntegerPair(pair) = returned else { return None; };
    if pair.caller_axes != [0, 1] || bool_axis >= 2 { return None; }
    charge_call_work(work, pair.pieces.len().saturating_mul(2))?;
    let numeric = 1 - bool_axis;
    let mut domains = [Vec::new(), Vec::new()];
    let mut intervals = [0usize; 2];
    for piece in &pair.pieces {
        if piece.anchor != 0 || matches!(piece.output, IntegerPairPartitionOutput::InputAffine(..)) { return None; }
        let lane = bool_result_lane(piece.inputs[bool_axis].singleton_value()?)?;
        let values = piece.inputs[numeric].as_ref();
        charge_call_work(work, values.interval_count().saturating_add(full_integer.interval_count()))?;
        if !values.is_subset_of(full_integer) { return None; }
        intervals[lane] = intervals[lane].checked_add(values.interval_count())?;
        domains[lane].push(values);
    }
    for (cells, count) in domains.into_iter().zip(intervals) {
        let depth = (usize::BITS - count.leading_zeros()) as usize;
        charge_call_work(work, count.saturating_mul(depth.saturating_mul(2).saturating_add(4))
            .saturating_add(full_integer.interval_count()))?;
        if !full_integer.is_subset_of(&IntegerSet::union(cells)) { return Some(false); }
    }
    Some(true)
}

#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn named_mixed_pair_checks_complete_integer_domain_in_each_singleton_tag() {
    let zero = BigInt::from(0);
    let one = BigInt::from(1);
    let integer = IntegerSet::ordinary_bool_domain();
    let full = || IntegerSet::ordinary_bool_domain();
    let piece = |tag, values| IntegerPairReturnPartition {
        orders:Vec::new(),span: super::ByteSpan { start: 0, end: 0 }, anchor: 0,
        inputs: [Rc::new(tag), Rc::new(values)], output: IntegerPairPartitionOutput::InputAlias(1),
    };
    let coverage = |pieces| covers_all_named_mixed_pair_inputs(
        &ActualCallResult::PartitionedIntegerPair(ProjectedIntegerPair { caller_axes: [0, 1], pieces }), 0, &integer, &mut 0,
    );
    assert_eq!(coverage(vec![
        piece(IntegerSet::singleton(&zero), IntegerSet::singleton(&zero)),
        piece(IntegerSet::singleton(&one), IntegerSet::singleton(&one)),
    ]), Some(false));
    assert_eq!(coverage(vec![piece(full(), full())]), None, "merged numeric interval cannot certify two Bool lanes");
    assert_eq!(coverage(vec![piece(IntegerSet::singleton(&zero), full()), piece(IntegerSet::singleton(&one), full())]), Some(true));
}

#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn named_pair_independence_allows_one_affine_output_but_not_coupled_inputs() {
    let values = Rc::new(IntegerSet::from_type(&ScalarType::I16).unwrap());
    let mut row = IntegerRow::new(vec![Rc::clone(&values), Rc::clone(&values), values]);
    let transform = Rc::new(IntegerAffineTransform { reflected: true, offset: BigInt::from(-1) });
    row.replace_affine_component(0,Some(Rc::new(IntegerAffineAxes { anchor: 1, members: vec![(2, Rc::clone(&transform))] })));
    assert_eq!(row.require_independent_named_pair(&mut 0), Some(()));
    row.replace_affine_component(1,Some(Rc::new(IntegerAffineAxes { anchor: 0, members: vec![(1, transform)] })));
    assert_eq!(row.require_independent_named_pair(&mut 0), None);
}

#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn named_pair_coverage_does_not_confuse_marginals_with_rectangular_coverage() {
    let zero = BigInt::from(0);
    let one = BigInt::from(1);
    let full = [IntegerSet::ordinary_bool_domain(), IntegerSet::ordinary_bool_domain()];
    let piece = |x, y| IntegerPairReturnPartition {
        orders:Vec::new(),span: super::ByteSpan { start: 0, end: 0 }, anchor: 0,
        inputs: [Rc::new(IntegerSet::singleton(x)), Rc::new(IntegerSet::singleton(y))],
        output: IntegerPairPartitionOutput::InputAlias(1),
    };
    let coverage = |pieces| covers_all_named_pair_inputs(
        &ActualCallResult::PartitionedIntegerPair(ProjectedIntegerPair { caller_axes: [0, 1], pieces }),
        &full, &mut 0,
    );
    assert_eq!(coverage(vec![piece(&zero, &zero), piece(&one, &one)]), Some(false));
    assert_eq!(coverage(vec![piece(&zero, &zero), piece(&zero, &one), piece(&one, &zero), piece(&one, &one)]), Some(true));
}

#[cfg(feature = "internal-checker")]
pub(super) fn verify_named_pair_return<'a>(
    producer: &'a FunctionCallSites, returned: &ActualCallResult, guards: &[IntegerSet; 2],
    goal: PartitionedProofGoal<'_>, work: &mut usize,
) -> Option<PartitionedCallProof<'a>> {
    let ActualCallResult::PartitionedIntegerPair(pair) = returned else { return None; };
    if pair.caller_axes != [0, 1] { return None; }
    verify_integer_product_return(producer, guards, goal, work,
        pair.pieces.iter().map(|p| (p.span, p.anchor, p.inputs.as_slice(), &p.output)))
}

#[cfg(feature = "internal-checker")]
fn verify_integer_product_return<'a,'p>(
    producer: &'a FunctionCallSites, guards: &[IntegerSet], goal: PartitionedProofGoal<'_>,
    work: &mut usize,
    pieces: impl Iterator<Item=(super::ByteSpan, usize, &'p [Rc<IntegerSet>], &'p IntegerPairPartitionOutput)>,
) -> Option<PartitionedCallProof<'a>> {
    let bindings = producer.boundary.checker_parameter_bindings.as_deref()?;
    let parameters = &producer.boundary.parameters;
    if parameters.len() != guards.len() || bindings.len() != guards.len() { return None; }
    let [result] = producer.boundary.results.as_slice() else { return None; };
    if let PartitionedProofGoal::EntryEquality(slot) | PartitionedProofGoal::EntryAffineComparison { slot, .. } = goal {
        if producer.boundary.parameters.get(slot)?.ty != result.ty { return None; }
    }
    if let PartitionedProofGoal::EntryAffineComparison { slot, transform, .. } = goal {
        if guards.iter().any(IntegerSet::is_empty) {
            return Some(PartitionedCallProof { applicable: false, covers_guard: false, failure: None });
        }
        let (min, max) = super::typecheck::integer_bounds(&result.ty)?;
        transform.fits(guards.get(slot)?, &min, &max)?;
    }
    let mut applicable = false;
    'pieces: for (span, anchor, inputs, output) in pieces {
        let return_expression = output;
        if anchor != 0 || inputs.len() != guards.len() { return None; }
        if matches!(output, IntegerPairPartitionOutput::InputAlias(slot) | IntegerPairPartitionOutput::InputAffine(slot, _)
            if producer.boundary.parameters.get(*slot).is_none_or(|entry| entry.ty != result.ty))
        {
            return None;
        }
        let mut cells = inputs.to_vec();
        let cost = |axis: usize| cells[axis].interval_count().saturating_add(guards[axis].interval_count());
        charge_call_work(work, (0..inputs.len()).fold(inputs.len().saturating_mul(2), |n, i| n.saturating_add(cost(i))))?;
        for (cell, guard) in cells.iter_mut().zip(guards) {
            match cell.intersection(guard) {
                IntegerIntersection::Changed(clipped) => *cell = Rc::new(clipped),
                IntegerIntersection::Empty => continue 'pieces,
                IntegerIntersection::Unchanged => continue,
            }
        }
        applicable = true;
        let constrain = |selected: &mut Rc<IntegerSet>, relation: IntegerRelation, bound: &BigInt, work: &mut usize| {
            charge_call_work(work, selected.interval_count().saturating_mul(2).saturating_add(1))?;
            let rejected = selected.keep_relation(relation, bound);
            let Some((first, _)) = rejected.extremes() else { return Some(None); };
            let example = first.clone();
            *selected = Rc::new(rejected);
            Some(Some(example))
        };
        let unequal = || IntegerRelation::from_operator(&BinaryOperator::NotEqual);
        let returned = match (goal, output) {
            (PartitionedProofGoal::Literal(relation, bound), IntegerPairPartitionOutput::Singleton(values)) => {
                let singleton = values.singleton_value()?;
                if relation.accepts(singleton.cmp(bound)) { continue; }
                singleton.clone()
            }
            (PartitionedProofGoal::Literal(relation, bound), IntegerPairPartitionOutput::InputAlias(slot)) => {
                let Some(example) = constrain(cells.get_mut(*slot)?, relation.complement(), bound, work)? else { continue; };
                example
            }
            (PartitionedProofGoal::Literal(relation, bound), IntegerPairPartitionOutput::InputAffine(slot, transform)) => {
                let (relation, cut) = transform.pull_back_cut(relation.complement(), bound);
                let Some(example) = constrain(cells.get_mut(*slot)?, relation, &cut, work)? else { continue; };
                transform.apply_point(&example)
            }
            (PartitionedProofGoal::EntryEquality(slot), IntegerPairPartitionOutput::Singleton(values)) => {
                let singleton = values.singleton_value()?;
                if constrain(cells.get_mut(slot)?, unequal()?, singleton, work)?.is_none() { continue; }
                singleton.clone()
            }
            (PartitionedProofGoal::EntryEquality(slot), IntegerPairPartitionOutput::InputAffine(output, transform))
                if slot == *output =>
            {
                if transform.identity_everywhere() { continue; }
                let source = cells.get_mut(slot)?;
                let example = if let Some(fixed) = transform.integral_reflection_fixed_point() {
                    let Some(example) = constrain(source, unequal()?, &fixed, work)? else { continue; };
                    example
                } else {
                    source.extremes()?.0.clone()
                };
                transform.apply_point(&example)
            }
            (PartitionedProofGoal::EntryEquality(slot), IntegerPairPartitionOutput::InputAlias(output)
                | IntegerPairPartitionOutput::InputAffine(output, _)) =>
            {
                if slot == *output { continue; }
                let evaluate = |input: &BigInt| match return_expression {
                    IntegerPairPartitionOutput::InputAffine(_, transform) => transform.apply_point(input),
                    _ => input.clone(),
                };
                let (first, last) = cells.get(*output)?.extremes()?;
                let old = cells.get(slot)?;
                // Fix a realizable source/result pair on one axis before
                // excluding it from the independent old coordinate.
                let first_value = evaluate(first);
                let (source, returned) = if old.singleton_value() == Some(&first_value) && first != last {
                    (last.clone(), evaluate(last))
                } else {
                    (first.clone(), first_value)
                };
                if constrain(cells.get_mut(slot)?, unequal()?, &returned, work)?.is_none() { continue; }
                *cells.get_mut(*output)? = Rc::new(IntegerSet::singleton(&source));
                returned
            }
            (PartitionedProofGoal::EntryAffineComparison { slot, transform, relation }, actual)
                if match actual {
                        IntegerPairPartitionOutput::Singleton(_) => true,
                        IntegerPairPartitionOutput::InputAlias(axis) | IntegerPairPartitionOutput::InputAffine(axis, _) => *axis == slot,
                    } =>
            {
                let actual = match actual {
                    IntegerPairPartitionOutput::Singleton(values) => AxisProofValue::Literal(values.singleton_value()?),
                    IntegerPairPartitionOutput::InputAlias(_) => AxisProofValue::Identity,
                    IntegerPairPartitionOutput::InputAffine(_, actual) => AxisProofValue::Affine(actual),
                };
                let cell = cells.get_mut(slot)?;
                let Some((violating, returned)) = rejected_entry_relation(cell, actual, relation, transform, work)?
                    else { continue; };
                *cell = violating;
                returned
            }
            (PartitionedProofGoal::EntryAffineComparison { slot, transform, relation }, actual) => {
                let expected = IntegerPairPartitionOutput::InputAffine(slot,Rc::clone(transform));
                let Some(point) = independent_product::refuting_point(&cells, actual, relation, &expected, work)?
                    else { continue; };
                let value = match actual {
                    IntegerPairPartitionOutput::Singleton(values) => values.singleton_value()?.clone(),
                    IntegerPairPartitionOutput::InputAlias(axis) => point.get(*axis)?.clone(),
                    IntegerPairPartitionOutput::InputAffine(axis, transform) => transform.apply_point(point.get(*axis)?),
                };
                cells = point.iter().map(|n| Rc::new(IntegerSet::singleton(n))).collect();
                value
            }
        };
        return Some(PartitionedCallProof { applicable, covers_guard: false, failure: Some(SymbolicLiteralFailure {
            output: span, returned, witness_outside_domain: false,
            state: IntegerInputs::from_cells(vec![cells]),
            axes: bindings.iter().zip(parameters).map(|(binding,p)| (binding,&p.ty)).collect(),
        }) });
    }
    Some(PartitionedCallProof { applicable, covers_guard: false, failure: None })
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
enum AxisProofValue<'a> {
    Literal(&'a BigInt),
    Identity,
    Affine(&'a IntegerAffineTransform),
}

/// Solve a comparison on one typed entry axis. The returned pair contains
/// actual violating entries and the observed result at their first point.
#[cfg(feature = "internal-checker")]
fn rejected_entry_relation(
    input: &Rc<IntegerSet>, actual: AxisProofValue<'_>, asserted: IntegerRelation,
    expected: &IntegerAffineTransform, work: &mut usize,
) -> Option<Option<(Rc<IntegerSet>, BigInt)>> {
    use std::cmp::Ordering::{Greater, Less};
    charge_call_work(work, input.interval_count().saturating_mul(3).saturating_add(5))?;
    let rejected_relation = asserted.complement();
    let rejected = if let AxisProofValue::Literal(value) = actual {
        // actual R expected(input) iff expected(input) reverse(R) actual.
        let (relation, cut) = expected.pull_back_cut(rejected_relation.reversed(), value);
        Rc::new(input.keep_relation(relation, &cut))
    } else {
        // Apply the inverse of the expected map to both sides. Now the
        // right side is the original input, with order reversed only when
        // the expected map has negative slope.
        let inverse = expected.inverse();
        let relative = if let AxisProofValue::Affine(actual) = actual { inverse.compose(actual) } else { inverse };
        let relation = if expected.reflected { rejected_relation.reversed() } else { rejected_relation };
        if !relative.reflected {
            if !relation.accepts(relative.offset.cmp(&BigInt::default())) { return Some(None); }
            Rc::clone(input)
        } else {
            // (-entry + c) R entry is 2*entry reverse(R) c. For odd c,
            // equality is impossible and the comparison changes between
            // floor(c/2) and the next integer, including negative c.
            let relation = relation.reversed();
            let bound = &relative.offset >> 1usize;
            let relation = if !relative.offset.bit(0) {
                relation
            } else {
                match (relation.accepts(Less), relation.accepts(Greater)) {
                    (true, true) => return make_entry_refutation(input, actual),
                    (false, false) => return Some(None),
                    (true, false) => IntegerRelation::from_operator(&BinaryOperator::LessEqual)?,
                    (false, true) => IntegerRelation::from_operator(&BinaryOperator::Greater)?,
                }
            };
            Rc::new(input.keep_relation(relation, &bound))
        }
    };
    make_entry_refutation(&rejected, actual)
}

#[cfg(feature = "internal-checker")]
fn make_entry_refutation(input: &Rc<IntegerSet>, actual: AxisProofValue<'_>) -> Option<Option<(Rc<IntegerSet>, BigInt)>> {
    let Some((first, _)) = input.extremes() else { return Some(None); };
    let value = match actual {
        AxisProofValue::Literal(value) => value.clone(),
        AxisProofValue::Identity => first.clone(),
        AxisProofValue::Affine(transform) => transform.apply_point(first),
    };
    Some(Some((Rc::clone(input), value)))
}

#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn ordered_entry_affine_failures_match_every_small_machine_value() {
    let points = (-4..=4).map(BigInt::from).collect::<Vec<_>>();
    let domain = Rc::new(IntegerSet::union(points.iter().map(IntegerSet::singleton).collect::<Vec<_>>().iter()));
    let relations = [BinaryOperator::Equal, BinaryOperator::NotEqual, BinaryOperator::Less,
        BinaryOperator::LessEqual, BinaryOperator::Greater, BinaryOperator::GreaterEqual];
    for expected_flip in [false, true] {
        for actual_flip in [false, true] {
            for offset in -3..=3 {
                let expected = IntegerAffineTransform::unit(expected_flip, BigInt::from(offset));
                let actual_map = IntegerAffineTransform::unit(actual_flip, BigInt::from(2 - offset));
                let constant = BigInt::from(offset - 1);
                for op in &relations {
                    let relation = IntegerRelation::from_operator(op).unwrap();
                    for actual in [AxisProofValue::Identity, AxisProofValue::Affine(&actual_map), AxisProofValue::Literal(&constant)] {
                        let actual_value = |point: &BigInt| match actual {
                            AxisProofValue::Identity => point.clone(),
                            AxisProofValue::Affine(map) => map.apply_point(point),
                            AxisProofValue::Literal(value) => value.clone(),
                        };
                        let failure = rejected_entry_relation(&domain, actual, relation, &expected, &mut 0).unwrap();
                        for point in &points {
                            let rejects = !relation.accepts(actual_value(point).cmp(&expected.apply_point(point)));
                            assert_eq!(failure.as_ref().is_some_and(|(set, _)| set.contains(point)), rejects);
                        }
                        if let Some((set, value)) = failure {
                            assert_eq!(value, actual_value(set.extremes().unwrap().0));
                        }
                    }
                }
            }
        }
    }
}

#[cfg(feature = "internal-checker")]
pub(super) fn covers_all_partitioned_call_inputs(
    returned: &ActualCallResult, domain: &IntegerSet, work: &mut usize,
) -> Option<bool> {
    let ActualCallResult::PartitionedInteger(pieces) = returned else { return None; };
    unary_partitions_cover(pieces, domain, work)
}

/// A projected Narrow may have fewer outputs than inputs only if the
/// exact typed evaluator certified the rest as pruned.
#[cfg(feature = "internal-checker")]
fn partitioned_history_covers(
    returned: &[IntegerReturnPartition], pruned: &[Rc<IntegerSet>], domain: &IntegerSet, work: &mut usize,
) -> Option<bool> {
    let intervals = returned.iter().map(|piece| piece.input.interval_count())
        .chain(pruned.iter().map(|set| set.interval_count())).try_fold(0usize, usize::checked_add)?;
    let sort_depth = (usize::BITS - intervals.leading_zeros()) as usize;
    charge_call_work(work, intervals.saturating_mul(sort_depth.saturating_mul(2).saturating_add(5))
        .saturating_add(domain.interval_count()))?;
    let outputs = IntegerSet::union(returned.iter().map(|piece| piece.input.as_ref()));
    let removed = IntegerSet::union(pruned.iter().map(Rc::as_ref));
    if !outputs.is_disjoint(&removed) { return Some(false); }
    let combined = IntegerSet::union([&outputs, &removed]);
    Some(combined.is_subset_of(domain) && domain.is_subset_of(&combined))
}

#[cfg(feature = "internal-checker")]
fn unary_partitions_cover(pieces: &[IntegerReturnPartition], domain: &IntegerSet, work: &mut usize) -> Option<bool> {
    charge_call_work(work, pieces.len())?;
    let intervals = pieces.iter().fold(0usize, |total, piece| total.saturating_add(piece.input.interval_count()));
    let sort_depth = (usize::BITS - intervals.leading_zeros()) as usize;
    charge_call_work(work, intervals.saturating_mul(sort_depth.saturating_mul(2).saturating_add(4))
        .saturating_add(domain.interval_count()))?;
    Some(domain.is_subset_of(&IntegerSet::union(pieces.iter().map(|piece| piece.input.as_ref()))))
}

#[cfg(feature = "internal-checker")]
pub(super) fn verify_partitioned_call_return<'a>(
    producer: &'a FunctionCallSites, returned: &ActualCallResult, domain: &IntegerSet,
    eligible_for_elision: bool, goal: PartitionedProofGoal<'_>, work: Option<&mut usize>,
) -> Option<PartitionedCallProof<'a>> {
    verify_single_axis_call_return(producer, returned, domain, eligible_for_elision, goal, work, false)
}

#[cfg(feature = "internal-checker")]
pub(super) fn verify_coincident_call_return<'a>(
    producer: &'a FunctionCallSites, returned: &ActualCallResult, domain: &IntegerSet,
    goal: PartitionedProofGoal<'_>, work: &mut usize,
) -> Option<PartitionedCallProof<'a>> {
    verify_single_axis_call_return(producer, returned, domain, false, goal, Some(work), true)
}

#[cfg(feature = "internal-checker")]
fn verify_single_axis_call_return<'a>(
    producer: &'a FunctionCallSites, returned: &ActualCallResult, domain: &IntegerSet,
    eligible_for_elision: bool, goal: PartitionedProofGoal<'_>, mut work: Option<&mut usize>,
    coincident: bool,
) -> Option<PartitionedCallProof<'a>> {
    let ActualCallResult::PartitionedInteger(pieces) = returned else { return None; };
    let bindings = producer.boundary.checker_parameter_bindings.as_deref()?;
    let parameters = producer.boundary.parameters.as_slice();
    let parameter = parameters.first()?;
    if bindings.len() != parameters.len()
        || (!coincident && parameters.len() != 1)
        || parameters.iter().any(|other| other.ty != parameter.ty)
        || matches!(goal, PartitionedProofGoal::EntryEquality(slot)
            | PartitionedProofGoal::EntryAffineComparison { slot, .. } if slot >= parameters.len())
    {
        return None;
    }
    if let PartitionedProofGoal::EntryAffineComparison { transform, .. } = goal {
        if domain.is_empty() {
            return Some(PartitionedCallProof { applicable: false, covers_guard: false, failure: None });
        }
        let [result] = producer.boundary.results.as_slice() else { return None; };
        if result.ty != parameter.ty { return None; }
        let (min, max) = super::typecheck::integer_bounds(&result.ty)?;
        transform.fits(domain, &min, &max)?;
    }
    let mut applicable = false;
    let mut can_elide = eligible_for_elision;
    let mut covered = Vec::new();
    let mut relational_work = 0;
    for piece in pieces {
        let relational = !matches!(&piece.output, IntegerPartitionOutput::Singleton(_));
        if relational { can_elide = false; }
        let cost = 1usize.saturating_add(piece.input.interval_count())
            .saturating_add(domain.interval_count());
        if let Some(work) = work.as_deref_mut() {
            charge_call_work(work, cost)?;
        } else if relational {
            charge_call_work(&mut relational_work, cost)?;
        }
        let input = match piece.input.intersection(domain) {
            IntegerIntersection::Unchanged => Rc::clone(&piece.input),
            IntegerIntersection::Empty => continue,
            IntegerIntersection::Changed(clipped) => Rc::new(clipped),
        };
        applicable = true;
        let failure = match (&goal, &piece.output) {
            (PartitionedProofGoal::EntryAffineComparison { transform, relation, .. }, output) => {
                let actual = match output {
                    IntegerPartitionOutput::Singleton(values) => AxisProofValue::Literal(values.singleton_value()?),
                    IntegerPartitionOutput::InputAlias => AxisProofValue::Identity,
                    IntegerPartitionOutput::InputAffine(transform) => AxisProofValue::Affine(transform),
                };
                let meter = work.as_deref_mut().unwrap_or(&mut relational_work);
                rejected_entry_relation(&input, actual, *relation, transform, meter)?
                    .map(|(entries, value)| (entries, Cow::Owned(value)))
            }
            (PartitionedProofGoal::Literal(relation, bound), IntegerPartitionOutput::Singleton(output)) => {
                let value = output.singleton_value()?;
                (!relation.accepts(value.cmp(bound))).then(|| (Rc::clone(&input), Cow::Borrowed(value)))
            }
            (PartitionedProofGoal::EntryEquality(_), IntegerPartitionOutput::Singleton(output)) => {
                let value = output.singleton_value()?;
                if input.singleton_value() == Some(value) { None } else {
                    let unequal = IntegerRelation::from_operator(&BinaryOperator::NotEqual)?;
                    Some((Rc::new(input.keep_relation(unequal, value)), Cow::Borrowed(value)))
                }
            }
            (PartitionedProofGoal::EntryEquality(_), IntegerPartitionOutput::InputAlias) => None,
            (PartitionedProofGoal::EntryEquality(_), IntegerPartitionOutput::InputAffine(transform)) => {
                let meter = work.as_deref_mut().unwrap_or(&mut relational_work);
                charge_call_work(meter, 1usize.saturating_add(input.interval_count().saturating_mul(2)))?;
                let violating = if transform.identity_everywhere() {
                    None
                } else if let Some(fixed) = transform.integral_reflection_fixed_point() {
                    let unequal = IntegerRelation::from_operator(&BinaryOperator::NotEqual)?;
                    Some(Rc::new(input.keep_relation(unequal, &fixed)))
                } else {
                    Some(Rc::clone(&input))
                };
                violating.and_then(|entries| {
                    let (example, _) = entries.extremes()?;
                    let returned = transform.apply_point(example);
                    Some((entries, Cow::Owned(returned)))
                })
            }
            (PartitionedProofGoal::Literal(relation, bound), output) => {
                let meter = work.as_deref_mut().unwrap_or(&mut relational_work);
                charge_call_work(meter, 1usize.saturating_add(input.interval_count().saturating_mul(2)))?;
                let rejected = relation.complement();
                let violating = match output {
                    IntegerPartitionOutput::InputAlias => input.keep_relation(rejected, bound),
                    IntegerPartitionOutput::InputAffine(transform) => {
                        let (relation, cut) = transform.pull_back_cut(rejected, bound);
                        input.keep_relation(relation, &cut)
                    }
                    IntegerPartitionOutput::Singleton(_) => return None,
                };
                if let Some((example, _)) = violating.extremes() {
                    let returned = match output {
                        IntegerPartitionOutput::InputAlias => example.clone(),
                        IntegerPartitionOutput::InputAffine(transform) => transform.apply_point(example),
                        IntegerPartitionOutput::Singleton(_) => return None,
                    };
                    Some((Rc::new(violating), Cow::Owned(returned)))
                } else {
                    None
                }
            }
        };
        if let Some((violating_inputs, value)) = failure {
            let violating_inputs = if matches!(goal, PartitionedProofGoal::EntryEquality(_) | PartitionedProofGoal::EntryAffineComparison { .. }) {
                Rc::new(IntegerSet::singleton(violating_inputs.extremes()?.0))
            } else {
                violating_inputs
            };
            let mut row = IntegerRow::new(vec![Rc::clone(&violating_inputs)]);
            for _ in 1..parameters.len() {
                row.append_alias(0, Rc::clone(&violating_inputs));
            }
            return Some(PartitionedCallProof { applicable: true, covers_guard: false, failure: Some(SymbolicLiteralFailure {
                output: piece.span, returned: value.into_owned(), witness_outside_domain: false, state: IntegerInputs(vec![row]),
                axes: bindings.iter().zip(parameters).map(|(binding, entry)| (binding, &entry.ty)).collect(),
            }) });
        }
        if can_elide {
            covered.push(input);
        }
    }
    let covers_guard = can_elide && applicable
        && domain.is_subset_of(&IntegerSet::union(covered.iter().map(Rc::as_ref)));
    Some(PartitionedCallProof { applicable, covers_guard, failure: None })
}

#[derive(Clone, Copy)]
pub(super) enum ProjectedCompanion<'a> {
    Unary,
    Fixed(ExactIntegerArgument<'a>),
    Equal,
    Independent { ty: &'a ScalarType, axis: usize },
}

pub(super) struct ProjectedIntegerArgument<'a> {
    pub(super) ty: &'a ScalarType,
    pub(super) caller_axis: usize,
    pub(super) slot: usize,
    path: &'a IntegerInputs,
    pub(super) companion: ProjectedCompanion<'a>,
    affine_work: Option<&'a mut usize>,
}

#[cfg(test)]
std::thread_local! {
    pub(super) static PROJECTED_ARGUMENT_MATERIALIZATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl ProjectedIntegerArgument<'_> {
    fn pair_projection_rows(&mut self, axes: [usize; 2]) -> Option<(IntegerInputs, bool)> {
        let mut affine_work = self.affine_work.as_deref_mut();
        let mut seeded_affine = false;
        let rows = self.path.0.iter().enumerate().map(|(index, row)| {
            let cost = 3usize.saturating_add(row[axes[0]].interval_count())
                .saturating_add(row[axes[1]].interval_count());
            if let Some(affine_work) = affine_work.as_deref_mut() {
                let comparisons = usize::BITS - row.equal_axes().len().leading_zeros();
                charge_call_work(affine_work, cost.saturating_add(2 * comparisons as usize))?;
            }
            let first_axis = row.canonical_axis(axes[0]);
            let second_axis = row.canonical_axis(axes[1]);
            let same = first_axis == second_axis;
            let projected_class = if let Some(class) = row.affine_class(first_axis) {
                if !same && class.contains(first_axis) && class.contains(second_axis) {
                    charge_call_work(affine_work.as_deref_mut()?, 1)?;
                    let transform = class.between(first_axis, second_axis)?;
                    seeded_affine = true;
                    Some(Rc::new(vec![Rc::new(IntegerAffineAxes { anchor: 0, members: vec![(1, transform)] })]))
                } else {
                    None
                }
            } else {
                None
            };
            let first = Rc::clone(&row[axes[0]]);
            let second = Rc::clone(&row[axes[1]]);
            let mut next = if same {
                let mut next = IntegerRow::new(vec![first]);
                next.append_alias(0, second);
                next
            } else {
                IntegerRow::new(vec![first, second])
            };
            next.affine = projected_class;
            // Zero denotes an unprojected root; a projected row records the
            // actual index of its originating caller row, not a small ID.
            next.projected_from = index.checked_add(1)?;
            Some(next)
        }).collect::<Option<Vec<_>>>()?;
        Some((IntegerInputs(rows), seeded_affine))
    }

    pub(super) fn materialize_bounded(&mut self) -> Option<Rc<IntegerSet>> {
        let Some(work) = self.affine_work.as_deref_mut() else { return self.materialize(); };
        #[cfg(test)]
        PROJECTED_ARGUMENT_MATERIALIZATIONS.with(|count| count.set(count.get() + 1));
        self.path.project_axis_bounded(self.caller_axis, work)
    }

    pub(super) fn materialize(&self) -> Option<Rc<IntegerSet>> {
        #[cfg(test)]
        PROJECTED_ARGUMENT_MATERIALIZATIONS.with(|count| count.set(count.get() + 1));
        self.path.project_axis(self.caller_axis)
    }
}

#[test]
fn bounded_projection_charges_shared_domain_by_row_not_interval() {
    let shared = Rc::new(IntegerSet::union((0..8).map(|value| IntegerSet::singleton(&BigInt::from(value * 2)))
        .collect::<Vec<_>>().iter()));
    let rows = IntegerInputs((0..16).map(|_| IntegerRow::new(vec![Rc::clone(&shared)])).collect());
    let mut work = FORMER_TRANSFER_CEILING - 16;
    let mut projection = ProjectedIntegerArgument {
        ty: &ScalarType::I8, caller_axis: 0, slot: 0, path: &rows,
        companion: ProjectedCompanion::Unary, affine_work: Some(&mut work),
    };
    assert!(Rc::ptr_eq(&projection.materialize_bounded().unwrap(), &shared));
    assert_eq!(work, FORMER_TRANSFER_CEILING);
}

#[test]
fn projected_sort_materializes_exact_distinct_intervals_past_old_ceiling() {
    let first = Rc::new(IntegerSet::singleton(&BigInt::from(1)));
    let second = Rc::new(IntegerSet::singleton(&BigInt::from(3)));
    let rows = IntegerInputs(vec![IntegerRow::new(vec![first]), IntegerRow::new(vec![second])]);
    let mut work = FORMER_TRANSFER_CEILING - 9;
    let mut projection = ProjectedIntegerArgument {
        ty: &ScalarType::I8, caller_axis: 0, slot: 0, path: &rows,
        companion: ProjectedCompanion::Unary, affine_work: Some(&mut work),
    };
    let values = projection.materialize_bounded().unwrap();
    assert!(values.intervals().eq([(&1.into(), &1.into()), (&3.into(), &3.into())]));
    assert!(work > FORMER_TRANSFER_CEILING);
}

#[cfg(feature = "internal-checker")]
pub(super) struct LocalPointeeTransition {
    pub(super) binding: ReferenceBindingId,
    pub(super) ty: ScalarType,
    pub(super) entry: BigInt,
    pub(super) exit: BigInt,
}

pub(super) enum NestedIntegerArgument<'a> {
    Single(Option<ExactIntegerArgument<'a>>),
    #[cfg(feature = "internal-checker")]
    RootLexical(ExactIntegerArgument<'a>),
    #[cfg(feature = "internal-checker")]
    ContextualValue(ExactIntegerArgument<'a>),
    Pair(ExactIntegerArgument<'a>, ExactIntegerArgument<'a>),
    Projected(ProjectedIntegerArgument<'a>),
    #[cfg(feature = "internal-checker")]
    UnitHistory(ProjectedUnitHistory<'a>),
}

#[cfg(feature = "internal-checker")]
pub(super) struct ProjectedUnitHistory<'a> {
    operands: &'a [CallableHistoryOperand<'a>],
    row: &'a IntegerRow,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
enum CallableHistoryOperand<'a> {
    Exact(ExactIntegerArgument<'a>),
    Axis(&'a ScalarType, usize),
}

#[cfg(feature = "internal-checker")]
fn callable_history_atom_fits(ty:&ScalarType, value:&BigInt)->bool {
    super::typecheck::integer_literal_fits_type(value,ty)
        || (*ty==ScalarType::Bool && (value==&BigInt::default() || value==&BigInt::from(1)))
}

#[cfg(feature = "internal-checker")]
impl<'a> NestedIntegerArgument<'a> {
    fn shared_scalar_history_factor(&self) -> bool {
        let Self::Projected(p)=self else { return false; };
        match p.companion {
            ProjectedCompanion::Equal => true,
            ProjectedCompanion::Independent { axis,.. } => matches!(p.path.0.as_slice(),[row]
                if row.linked_axes(p.caller_axis,axis)),
            _ => false,
        }
    }

    fn callable_history_operands(&self, retain_exact_link: bool) -> Option<[Option<CallableHistoryOperand<'a>>; 2]> {
        use CallableHistoryOperand::{Axis, Exact};
        Some(match self {
            Self::Single(None) => [None, None],
            Self::Single(Some(arg)) | Self::RootLexical(arg) => [Some(Exact(*arg)), None],
            Self::Pair(left, right) => [Some(Exact(*left)), Some(Exact(*right))],
            Self::Projected(projected) => {
                let here = Some(Axis(projected.ty, projected.caller_axis));
                match (projected.slot, projected.companion) {
                    (0, ProjectedCompanion::Unary) => [here, None],
                    (0, ProjectedCompanion::Equal) => [here, here],
                    (0, ProjectedCompanion::Fixed(fixed)) => [here, Some(Exact(fixed))],
                    (1, ProjectedCompanion::Fixed(fixed)) => [Some(Exact(fixed)), here],
                    (0, ProjectedCompanion::Independent { ty, axis }) => {
                        let [row] = projected.path.0.as_slice() else { return None; };
                        if !retain_exact_link && row.linked_axes(projected.caller_axis, axis) { return None; }
                        [here, Some(Axis(ty, axis))]
                    }
                    // The caller can hold aliased/affine slots. Do not lift
                    // those into a product of independent child domains.
                    _ => return None,
                }
            }
            _ => return None,
        })
    }

    pub(super) fn callable_history_entry(&self, parameters: &[ScalarType], work: &std::cell::Cell<usize>)
        -> Option<CallableHistoryEntry>
    {
        use CallableHistoryOperand::{Axis, Exact};
        if let Self::UnitHistory(projected) = self {
            return projected.entry(parameters, work);
        }
        let operands = self.callable_history_operands(true)?;
        if operands.iter().flatten().count() != parameters.len() { return None; }
        if let Self::Projected(projection)=self {
            let [row]=projection.path.0.as_slice() else {return None;};
            if parameters.len()==2 && (row.symbolic_order() || self.shared_scalar_history_factor()) {
                return ProjectedUnitHistory { operands:&operands.into_iter().flatten().collect::<Vec<_>>(),row }
                    .entry(parameters,work);
            }
        }
        let mut charged = work.get();
        charge_call_work(&mut charged, parameters.len())?;
        let mut domains = Vec::with_capacity(parameters.len());
        for (operand, parameter) in operands.into_iter().flatten().zip(parameters) {
            let domain = match operand {
                Exact((ty, value)) if ty == parameter && callable_history_atom_fits(ty,value) => {
                    charge_call_work(&mut charged, 1)?;
                    Rc::new(IntegerSet::singleton(value))
                }
                Axis(ty, axis) if ty == parameter => {
                    let Self::Projected(projection) = self else { return None; };
                    let [row] = projection.path.0.as_slice() else { return None; };
                    let values = row.get(axis)?;
                    charge_call_work(&mut charged, values.interval_count())?;
                    Rc::clone(values)
                }
                _ => return None,
            };
            domains.push(domain);
        }
        work.set(charged);
        Some(CallableHistoryEntry(IntegerInputs(vec![IntegerRow::new(domains)])))
    }
}

#[cfg(feature = "internal-checker")]
impl ProjectedUnitHistory<'_> {
    fn entry(&self, parameters: &[ScalarType], work: &std::cell::Cell<usize>) -> Option<CallableHistoryEntry> {
        self.entry_with_orders(parameters,work,true)
    }

    fn entry_with_orders(&self, parameters: &[ScalarType], work: &std::cell::Cell<usize>,
        export_order:bool,
    ) -> Option<CallableHistoryEntry> {
        use CallableHistoryOperand::{Axis, Exact};
        let integer_parameters = parameters.iter().filter(|ty| !matches!(ty, ScalarType::F32 | ScalarType::F64));
        if self.operands.len() != integer_parameters.clone().count() { return None; }
        let mut charged = work.get();
        charge_call_work(&mut charged, parameters.len())?;
        let mut row = IntegerRow::new(Vec::with_capacity(parameters.len()));
        let mut aliases = HashMap::new();
        // The first argument in the caller's affine class is the anchor
        // of the callee's projected class, even if the original anchor
        // was not passed or appears later in the argument list.
        let mut projected_affine:HashMap<usize,(usize,usize)>=HashMap::new();
        for (slot, (operand, parameter)) in self.operands.iter().zip(integer_parameters).enumerate() {
            match *operand {
                Exact((ty, value)) if ty == parameter && callable_history_atom_fits(ty,value) => {
                    row.cells.push(Rc::new(IntegerSet::singleton(value)));
                }
                Axis(ty, axis) if ty == parameter => {
                    let domain = self.row.get(axis)?;
                    charge_call_work(&mut charged, domain.interval_count())?;
                    let canonical = self.row.canonical_axis(axis);
                    if let Some(&first) = aliases.get(&canonical) {
                        row.append_alias(first, Rc::clone(domain));
                    } else {
                        aliases.insert(canonical, slot);
                        if let Some(class) = self.row.affine_class(canonical) {
                            if let Some(&(parent_anchor, child_anchor)) = projected_affine.get(&class.anchor) {
                                let projection = class.between(parent_anchor, canonical)?;
                                let plan = row.prepare_affine(child_anchor, domain, &projection, &mut charged)?;
                                row.append_affine(plan);
                                if row.get(slot)?.as_ref() != domain.as_ref() { return None; }
                                continue;
                            }
                            projected_affine.insert(class.anchor,(canonical,slot));
                        }
                        row.cells.push(Rc::clone(domain));
                    }
                }
                _ => return None,
            }
        }
        if self.row.symbolic_order() && export_order {
            let axes=self.operands.iter().enumerate().filter_map(|(position,operand)| match operand {
                Axis(_,axis)=>Some((*axis,position,BigInt::default())),
                Exact(..)=>None,
            }).collect::<Vec<_>>();
            let orders=self.row.project_orders(&axes,&mut charged)?;
            let mut closed=row.normalize_orders(&orders,&mut charged)?.0;
            if closed.len()!=1 {return None;}
            row=closed.pop()?;
        }
        let rows=if self.row.additive_sum_facts.is_some() {
            if !export_order { return None; }
            additive_rows::sum_call_entry(self.row,row,&aliases,&mut charged)?
        } else {vec![row]};
        work.set(charged);
        Some(CallableHistoryEntry(IntegerInputs(rows)))
    }
}

#[cfg(feature = "internal-checker")]
type ComputedUnitOperands = Vec<(usize, BigInt)>;

#[cfg(all(test, feature = "internal-checker"))]
thread_local! {
    static OBSERVED_UNIT_ARGUMENT_EVALUATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(all(test, feature = "internal-checker"))]
pub(super) fn take_observed_unit_argument_evaluations() -> usize {
    OBSERVED_UNIT_ARGUMENT_EVALUATIONS.with(|total| total.replace(0))
}

#[cfg(feature = "internal-checker")]
pub(super) fn apply_observed_integer_operator(ty:&ScalarType, op:&BinaryOperator, left:BigInt, right:BigInt) -> Option<BigInt> {
    let (min,max)=super::typecheck::integer_bounds(ty)?;
    apply_observed_integer_operator_with_bounds(op,left,right,&min,&max)
}

#[cfg(feature = "internal-checker")]
fn apply_observed_integer_operator_with_bounds(
    op:&BinaryOperator, left:BigInt, right:BigInt, min:&BigInt, max:&BigInt,
)->Option<BigInt> {
    let result=match op {
        BinaryOperator::BitAnd => left & right,
        BinaryOperator::BitXor => left ^ right,
        BinaryOperator::BitOr => left | right,
        BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight => {
            let count=usize::try_from(&right).ok()?;
            let mask=max-min;
            let width=usize::try_from(mask.bits()).ok()?;
            if count>=width { return None; }
            if *op==BinaryOperator::ShiftRight {
                left >> count
            } else {
                // The ordinary LLVM shl keeps the low width bits, even
                // for signed input. Interpret that bit pattern as the
                // authored integer type instead of checking for overflow.
                let bits=(left << count) & &mask;
                if &bits>max { bits-(mask+1) } else { bits }
            }
        }
        _ => AuthoredIntegerOperation::checked(op)?.apply(Cow::Owned(left),Cow::Owned(right),min,max)?,
    };
    (min<=&result && &result<=max).then_some(result)
}

#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn observed_fixed_width_shifts_match_typed_bit_patterns() {
    use BinaryOperator::{ShiftLeft, ShiftRight};
    for (ty,op,left,count,result) in [
        (ScalarType::I32,ShiftLeft,1,0,Some(1)),
        (ScalarType::I32,ShiftLeft,1,31,Some(i64::from(i32::MIN))),
        (ScalarType::I32,ShiftLeft,-1,1,Some(-2)),
        (ScalarType::I32,ShiftLeft,i64::from(i32::MIN),1,Some(0)),
        (ScalarType::U8,ShiftLeft,129,1,Some(2)),
        (ScalarType::U8,ShiftRight,128,7,Some(1)),
        (ScalarType::I32,ShiftRight,-2,1,Some(-1)),
        (ScalarType::I32,ShiftLeft,1,-1,None),
        (ScalarType::I32,ShiftLeft,1,32,None),
        (ScalarType::I32,ShiftRight,1,32,None),
        (ScalarType::U8,ShiftLeft,1,8,None),
    ] {
        assert_eq!(apply_observed_integer_operator(&ty,&op,left.into(),count.into()),
            result.map(BigInt::from), "{ty:?} {left} {op:?} {count}");
    }
}

#[cfg(feature = "internal-checker")]
fn compute_observed_unit_operands(calls: &FunctionCallSites, expression: OccurrenceOrdinal,
    signature: &CheckedCallSignature, roots: &IntegerRoots<'_>, row: &mut IntegerRow,
) -> Option<(ComputedUnitOperands, Vec<(usize,projected_f32::ExactF32)>)> {
    let mut out = Vec::new();
    let mut floats = Vec::new();
    if roots.observed_float_field_read.is_none() || !row.has_projected_storage() { return Some((out,floats)); }
    for (slot, parameter) in signature.parameters.iter().enumerate() {
        if !is_integer_type(parameter) && *parameter != ScalarType::F32 { continue; }
        let OccurrenceNode::Expression(argument) = calls.structure.edges.get(&(
            OccurrenceParent::Expression(expression), OccurrenceEdge::CallArgument(slot),
        ))? else { return None; };
        if calls.structure.checked_types.expressions.get(argument)? != parameter { return None; }
        if *parameter == ScalarType::F32 {
            let value = if let Some(place) = observed_f32_array::expression(calls,*argument) {
                observed_f32_array::read(calls,place,roots,row)?
            } else { exact_observed_float_operand(calls,*argument,row)? };
            floats.push((slot,value));
            continue;
        }
        if !calls.structure.prepared_range_binary.contains_key(argument) { continue; }
        // Only literal and lexical arithmetic leaves are admitted. The
        // same evaluator rejects a storage read, getter, or impure call
        // before consuming an effect in this lane.
        #[cfg(test)]
        OBSERVED_UNIT_ARGUMENT_EVALUATIONS.with(|total| total.set(total.get().saturating_add(1)));
        let value = observed_integer::evaluate_pure_argument(calls,*argument,roots,row)?;
        out.push((slot,value));
    }
    Some((out,floats))
}

#[cfg(feature = "internal-checker")]
fn projected_unit_operands<'a>(
    calls: &'a FunctionCallSites, expression: OccurrenceOrdinal, signature: &'a CheckedCallSignature,
    roots: &IntegerRoots<'_>, path: &'a IntegerInputs, computed: &'a [(usize, BigInt)], work: &mut usize,
    argument_offset: usize,
) -> Option<Vec<CallableHistoryOperand<'a>>> {
    let [row] = path.0.as_slice() else { return None; };
    if row.has_closed_radix() { return None; }
    let live = signature.parameters.get(argument_offset..)?;
    charge_call_work(work, live.len())?;
    let mut operands = Vec::with_capacity(live.len());
    let mut computed = computed.iter().peekable();
    for (slot, parameter) in signature.parameters.iter().enumerate().skip(argument_offset) {
        if matches!(parameter, ScalarType::F32 | ScalarType::F64) {
            // A read of a by-value formal returns normally, regardless of its IEEE bits.
            // Keep the *authored* slot until the operand's type and identity are checked.
            // Computed expressions need ordered effects of their own and aren't erased.
            let OccurrenceNode::Expression(arg) = calls.structure.edges.get(&(
                OccurrenceParent::Expression(expression), OccurrenceEdge::CallArgument(slot),
            ))? else { return None; };
            if calls.structure.checked_types.expressions.get(arg)? != parameter { return None; }
            if row.has_projected_storage() && *parameter == ScalarType::F32 {
                // Exact values for these prepared slots travel through the
                // observed Unit entry, not the compact integer operands.
                continue;
            }
            let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(*arg)? else { return None; };
            if !calls.boundary.checker_parameter_bindings.as_ref()?.iter().zip(&calls.boundary.parameters)
                .any(|(id, formal)| id == binding && &formal.ty == parameter) { return None; }
            continue;
        }
        if computed.peek().is_some_and(|(index, _)| *index == slot) {
            let (_, value) = computed.next()?;
            operands.push(CallableHistoryOperand::Exact((parameter,value)));
            continue;
        }
        if row.has_projected_storage() {
            let (argument,ty) = checked_scalar_call_argument_at(&calls.structure,expression,slot,*parameter==ScalarType::Bool,false)?;
            if ty != parameter { return None; }
            if let Some(value) = calls.structure.prepared_range_literals.get(&argument) {
                operands.push(CallableHistoryOperand::Exact((ty,value)));
                continue;
            }
        }
        let operand = match nested_integer_operand(calls, expression, slot, roots, path, *parameter==ScalarType::Bool, Some(work))? {
            NestedIntegerOperand::Exact((ty, value)) if ty == parameter => CallableHistoryOperand::Exact((ty, value)),
            NestedIntegerOperand::Axis(ty, axis) if ty == parameter => CallableHistoryOperand::Axis(ty, axis),
            _ => return None,
        };
        operands.push(operand);
    }
    if computed.next().is_some() { return None; }
    Some(operands)
}

#[cfg(feature = "internal-checker")]
fn exact_observed_float_operand(calls: &FunctionCallSites, at: OccurrenceOrdinal, row: &IntegerRow) -> Option<projected_f32::ExactF32> {
    if calls.structure.checked_types.expressions.get(&at)? != &ScalarType::F32 { return None; }
    if let Some(bits) = calls.structure.projected_f32_literals.get(&at) { return projected_f32::ExactF32::checked_bits(*bits); }
    let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(at)? else { return None; };
    row.read_observed_float(binding)
}

enum NestedIntegerOperand<'a> {
    Exact(ExactIntegerArgument<'a>),
    Axis(&'a ScalarType, usize),
}

fn nested_integer_operand<'a>(
    calls: &'a FunctionCallSites, expression: OccurrenceOrdinal, slot: usize,
    roots: &IntegerRoots<'_>, path: &'a IntegerInputs, allow_bool: bool, work: Option<&mut usize>,
) -> Option<NestedIntegerOperand<'a>> {
    let (argument, ty) = checked_scalar_call_argument_at(&calls.structure, expression, slot, allow_bool, false)?;
    if let Some(value) = scalar_call_literal(&calls.structure, argument, ty, allow_bool) {
        return Some(NestedIntegerOperand::Exact((ty, value)));
    }
    let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(argument)? else { return None; };
    nested_lexical_operand(ty, binding, roots, path, work)
}

fn nested_lexical_operand<'a>(
    ty: &'a ScalarType, binding: &ReferenceBindingId, roots: &IntegerRoots<'_>,
    path: &'a IntegerInputs, work: Option<&mut usize>,
) -> Option<NestedIntegerOperand<'a>> {
    let (axis, binding_type) = roots.lookup(binding)?;
    if binding_type != ty {
        return None;
    }
    let singleton = if let Some(work) = work {
        path.singleton_axis_with(axis, || charge_call_work(work, 1)).map(|(value, _)| value)
    } else {
        path.singleton_at(axis)
    };
    Some(match singleton {
        Some(value) => NestedIntegerOperand::Exact((ty, value)),
        None => NestedIntegerOperand::Axis(ty, axis),
    })
}

fn nested_pair_argument<'a>(
    calls: &'a FunctionCallSites, expression: OccurrenceOrdinal, roots: &IntegerRoots<'_>, path: &'a IntegerInputs,
    allow_projection: bool, allow_equal: bool, allow_independent: bool, allow_bool: bool, mut work: Option<&mut usize>,
) -> Option<NestedIntegerArgument<'a>> {
    let first = nested_integer_operand(calls, expression, 0, roots, path, allow_bool, work.as_deref_mut())?;
    let second = nested_integer_operand(calls, expression, 1, roots, path, allow_bool, work.as_deref_mut())?;
    classify_nested_pair(first, second, path, allow_projection, allow_equal, allow_independent, work)
}

fn classify_nested_pair<'a>(
    first: NestedIntegerOperand<'a>, second: NestedIntegerOperand<'a>, path: &'a IntegerInputs,
    allow_projection: bool, allow_equal: bool, allow_independent: bool, mut work: Option<&mut usize>,
) -> Option<NestedIntegerArgument<'a>> {
    let mut equal_axes = |left, right| {
        left == right || path.0.iter().all(|row| {
            if let Some(work) = work.as_deref_mut() {
                // One binary search per canonical lookup, not a scan of all aliases.
                let comparisons = usize::BITS - row.equal_axes().len().leading_zeros();
                if charge_call_work(work, 1 + 2 * comparisons as usize).is_none() { return false; }
            }
            row.canonical_axis(left) == row.canonical_axis(right)
        })
    };
    let (ty, caller_axis, slot, companion) = match (first, second) {
        (NestedIntegerOperand::Exact(first), NestedIntegerOperand::Exact(second)) =>
            return Some(NestedIntegerArgument::Pair(first, second)),
        (NestedIntegerOperand::Axis(ty, axis), NestedIntegerOperand::Exact(fixed)) if allow_projection =>
            (ty, axis, 0, ProjectedCompanion::Fixed(fixed)),
        (NestedIntegerOperand::Exact(fixed), NestedIntegerOperand::Axis(ty, axis)) if allow_projection =>
            (ty, axis, 1, ProjectedCompanion::Fixed(fixed)),
        (NestedIntegerOperand::Axis(left_ty, left), NestedIntegerOperand::Axis(right_ty, right))
            if allow_equal && left_ty == right_ty && equal_axes(left, right) =>
            (left_ty, left, 0, ProjectedCompanion::Equal),
        (NestedIntegerOperand::Axis(ty, left), NestedIntegerOperand::Axis(right_ty, right)) if allow_independent =>
            (ty, left, 0, ProjectedCompanion::Independent { ty: right_ty, axis: right }),
        _ => return None,
    };
    Some(NestedIntegerArgument::Projected(ProjectedIntegerArgument { ty, caller_axis, slot, path, companion, affine_work: None }))
}

fn actual_nested_argument<'a>(
    calls: &'a FunctionCallSites,
    expression: OccurrenceOrdinal,
    roots: &IntegerRoots<'_>,
    path: &'a IntegerInputs,
    allow_projection: bool, allow_bool: bool, work: Option<&mut usize>,
) -> NestedIntegerArgument<'a> {
    classify_nested_single(
        nested_integer_operand(calls, expression, 0, roots, path, allow_bool, work),
        path, allow_projection,
    )
}

fn classify_nested_single<'a>(
    operand: Option<NestedIntegerOperand<'a>>, path: &'a IntegerInputs, allow_projection: bool,
) -> NestedIntegerArgument<'a> {
    match operand {
        Some(NestedIntegerOperand::Exact(argument)) => NestedIntegerArgument::Single(Some(argument)),
        Some(NestedIntegerOperand::Axis(ty, caller_axis)) if allow_projection =>
            NestedIntegerArgument::Projected(ProjectedIntegerArgument {
                ty, caller_axis, slot: 0, path, companion: ProjectedCompanion::Unary, affine_work: None,
            }),
        _ => NestedIntegerArgument::Single(None),
    }
}

#[cfg(feature = "internal-checker")]
fn ordinary_directive_arguments<'a>(
    operands: &'a [super::reference::CheckerDirectiveCallOperand], parameters: &'a [ScalarType],
    roots: &IntegerRoots<'_>, path: &'a IntegerInputs, unary_projection: bool, pair_projection: bool,
    mut work: Option<&mut usize>,
) -> Option<NestedIntegerArgument<'a>> {
    use super::reference::CheckerDirectiveCallOperand as Operand;
    let mut resolve = |operand: &'a Operand, ty: &'a ScalarType| match operand {
        Operand::Literal(value) => Some(NestedIntegerOperand::Exact((ty, value))),
        Operand::Lexical(binding) => nested_lexical_operand(ty, binding, roots, path, work.as_deref_mut()),
    };
    match (operands, parameters) {
        ([], []) => Some(NestedIntegerArgument::Single(None)),
        ([operand], [ty]) => Some(classify_nested_single(Some(resolve(operand, ty)?), path, unary_projection)),
        ([left, right], [left_ty, right_ty]) => {
            let left = resolve(left, left_ty)?;
            let right = resolve(right, right_ty)?;
            classify_nested_pair(left, right, path, pair_projection, pair_projection, pair_projection, work)
        }
        _ => None,
    }
}

pub(super) type ActualCallHandler<'a, 'handler> =
    dyn FnMut(
        &'a FunctionCallSites, OccurrenceOrdinal, &CheckedCallSignature, NestedIntegerArgument<'_>, &ScalarType,
    ) -> Option<ActualCallResult> + 'handler;

pub(super) fn check_integer_requirements_with_calls<'a>(
    calls: &'a FunctionCallSites,
    exact_arguments: Option<&[&BigInt]>,
    handle_call: &mut ActualCallHandler<'a, '_>,
) -> Option<Result<bool, IntegerCheckFailure<'a>>> {
    let tail = if exact_arguments.is_none() { integer_tail_type(calls) } else { None };
    run_integer_callable::<false, false, _>(calls, tail, None, None, &mut [], exact_arguments, Some(handle_call), None, false, ())
        .map(|result| result.map(|coverage| matches!(coverage, ProofCoverage::Applicable(true))))
}

pub(super) fn proves_requirement_with_imported_root_local<'a>(
    calls: &'a FunctionCallSites,
    local: ImportedLocal<'a>,
) -> Option<bool> {
    if matches!(&local.values, ImportedIntegerValues::Ready(values, _) if values.is_empty()) {
        return None;
    }
    match run_integer_callable::<true, false, _>(calls, integer_tail_type(calls), None, None, &mut [Some(local)], None, None, None, false, ())? {
        Ok(ProofCoverage::Applicable(true)) => Some(true),
        Ok(ProofCoverage::Applicable(false)) => None,
        Ok(ProofCoverage::NoApplicableInputs) => None,
        Err(_) => Some(false),
    }
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
struct ImportedRequirementConditions<const PAIR_LOCALS: bool = false> { comparisons: bool, enum_match: Option<usize> }

impl<'a, const PAIR_LOCALS: bool> ScopedAuthoredReturn<'a> for ImportedRequirementConditions<PAIR_LOCALS> {
    const ENABLED: bool = false;
    #[cfg(feature = "internal-checker")]
    const ALLOW_ORDINARY_INTEGER_LOCALS: bool = PAIR_LOCALS;
    #[cfg(feature = "internal-checker")]
    fn allows_extended_scalar_locals(self) -> bool { PAIR_LOCALS }
    #[cfg(feature = "internal-checker")]
    fn allows_imported_condition_comparisons(self) -> bool { self.comparisons }
    #[cfg(feature = "internal-checker")]
    fn allows_imported_boolean_entry(self) -> bool { self.comparisons }
    fn imported_enum_match_position(self) -> Option<usize> { self.enum_match }
    fn at(
        self, _: &FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &ScalarType,
        _: &IntegerRoots<'_>, _: &IntegerInputs,
    ) -> Option<&'a BigInt> { None }
}

pub(super) fn collect_ordered_imported_root_locals<'a>(
    calls: &'a FunctionCallSites, imports: &mut [Option<ImportedLocal<'a>>], prepared_comparisons: bool,
    enum_match: Option<usize>,
    sink: &mut dyn FnMut(IntegerCheckFailure<'a>),
) -> Option<bool> {
    let mut failures = IntegerFailureCollection {
        continuation: IntegerRequirementContinuation::Empty, projected: None, allow_projected_calls: false, allow_contextual_local_transfers: false, sink,
    };
    #[cfg(feature = "internal-checker")]
    let pair_locals=has_imported_pair_locals(imports);
    #[cfg(not(feature = "internal-checker"))]
    let pair_locals=false;
    let observed=if pair_locals {
        run_integer_callable::<true, true, _>(
            calls, integer_tail_type(calls), None, None, imports, None, None, Some(&mut failures), false,
            ImportedRequirementConditions::<true> { comparisons: prepared_comparisons, enum_match },
        )
    } else {
        run_integer_callable::<true, true, _>(
            calls, integer_tail_type(calls), None, None, imports, None, None, Some(&mut failures), false,
            ImportedRequirementConditions::<false> { comparisons: prepared_comparisons, enum_match },
        )
    };
    let ProofCoverage::Applicable(active) = observed?.ok()? else { return None; };
    Some(active)
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
struct TrackImportedRequirementConditions<'a,const PAIR_LOCALS: bool>(&'a std::cell::RefCell<CallableHistories<'a>>);

#[cfg(feature = "internal-checker")]
fn has_imported_pair_locals(imports:&[Option<ImportedLocal<'_>>])->bool {
    imports.iter().flatten().any(|local|matches!(local.values,
        ImportedIntegerValues::Shared {result:ImportedVerifiedReturn::PairPartitions(_),..}))
}

#[cfg(feature = "internal-checker")]
impl<'a,const PAIR_LOCALS: bool> ScopedAuthoredReturn<'a> for TrackImportedRequirementConditions<'a,PAIR_LOCALS> {
    const ENABLED: bool = false;
    #[cfg(feature = "internal-checker")]
    const ALLOW_ORDINARY_INTEGER_LOCALS: bool = PAIR_LOCALS;
    #[cfg(feature = "internal-checker")]
    fn allows_extended_scalar_locals(self) -> bool { PAIR_LOCALS }
    fn callable_history(self) -> Option<&'a std::cell::RefCell<CallableHistories<'a>>> { Some(self.0) }
    fn at(
        self, _: &FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &ScalarType,
        _: &IntegerRoots<'_>, _: &IntegerInputs,
    ) -> Option<&'a BigInt> { None }
}

#[cfg(feature = "internal-checker")]
pub(super) fn select_ordered_imported_root_locals<'a>(
    calls: &'a FunctionCallSites, imports: &mut [Option<ImportedLocal<'a>>],
    work: &std::cell::Cell<usize>, mut select: impl FnMut(IntegerCheckFailure<'_>, Vec<CallableHistoryStep>) -> Option<bool>,
) -> Option<CallableHistoryCompletion> {
    let histories = std::cell::RefCell::new(CallableHistories {
        shared: false, work, outgoing_call: None, scalar_return_steps: None,
        step_owner: None, stopped: false, nodes: Vec::new(), interned: HashMap::new(),
        unit_return_arity: None, unit_return_paths: None, received_unit_paths: None,
    });
    let mut unsupported = false;
    let mut sink = |mut failure: IntegerCheckFailure<'_>| {
        let mut trace = histories.borrow_mut();
        let admission = (|| {
            let history = failure.state.0.first()?.callable_history;
            trace.charge(failure.state.0.len().saturating_add(failure.axes.len()))?;
            let steps = trace.steps(history)?;
            for row in &mut failure.state.0 {
                if row.callable_history != history { return None; }
                row.callable_history = 0;
            }
            select(failure, steps)
        })();
        match admission {
            Some(done) => trace.stopped = done,
            None => { unsupported = true; trace.stopped = true; }
        }
    };
    let mut failures = IntegerFailureCollection {
        continuation: IntegerRequirementContinuation::Empty, projected: None, allow_projected_calls: false,
        allow_contextual_local_transfers: false, sink: &mut sink,
    };
    // Move the input receipts into this run so they can be reborrowed
    // for the same short lifetime as the structural-history arena.
    fn shorten_imports<'scope, 'run>(imports: &mut [Option<ImportedLocal<'scope>>]) -> Option<Vec<Option<ImportedLocal<'run>>>>
    where 'scope: 'run,
    {
        imports.iter_mut().map(|slot| {
            let Some(ImportedLocal { position, values, guards })=slot.take() else { return Some(None); };
            // Only a previously verified immutable receipt belongs on this
            // route. A deferred activation is not a verified summary.
            let ImportedIntegerValues::Shared { result, guards: entry_guards, domain, meter_rectangle, full_ranked_meter }=values
                else { return None; };
            Some(Some(ImportedLocal { position, guards, values: ImportedIntegerValues::Shared {
                result, guards: entry_guards, domain, meter_rectangle, full_ranked_meter,
            } }))
        }).collect()
    }
    let mut local_imports=shorten_imports(imports)?;
    let verdict=if has_imported_pair_locals(&local_imports) {
        run_integer_callable::<true, true, _>(
            calls, integer_tail_type(calls), None, None, &mut local_imports, None, None, Some(&mut failures), false,
            TrackImportedRequirementConditions::<true>(&histories),
        )
    } else {
        run_integer_callable::<true, true, _>(
            calls, integer_tail_type(calls), None, None, &mut local_imports, None, None, Some(&mut failures), false,
            TrackImportedRequirementConditions::<false>(&histories),
        )
    };
    if unsupported { return None; }
    if histories.borrow().stopped { return Some(CallableHistoryCompletion::LimitReached); }
    let ProofCoverage::Applicable(active) = verdict?.ok()? else { return None; };
    Some(CallableHistoryCompletion::Exhausted(active))
}

#[cfg(test)]
pub(super) fn observe_integer_returns(
    calls: &FunctionCallSites,
) -> Option<Result<Vec<IntegerReturningPath<'_>>, IntegerCheckFailure<'_>>> {
    match observe_integer_returns_in_scope(calls, None, None, false, ())? {
        Ok(ProofCoverage::Applicable(paths)) => Some(Ok(paths)),
        Ok(ProofCoverage::NoApplicableInputs) => None,
        Err(failure) => Some(Err(failure)),
    }
}

#[cfg(feature = "internal-checker")]
pub(super) struct FixedArrayReturnFailure {
    pub(super) cell: Option<(usize, BigInt)>,
    pub(super) span: super::ByteSpan,
    pub(super) inputs: IntegerInputs,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
pub(super) enum FixedArrayQuantifier<W> {
    All,
    ExplicitWitness(W),
    FindWitness,
}

#[cfg(feature = "internal-checker")]
impl<W> FixedArrayQuantifier<W> {
    pub(super) fn as_ref(&self) -> FixedArrayQuantifier<&W> {
        match self {
            Self::All => FixedArrayQuantifier::All,
            Self::ExplicitWitness(witness) => FixedArrayQuantifier::ExplicitWitness(witness),
            Self::FindWitness => FixedArrayQuantifier::FindWitness,
        }
    }
}

#[cfg(feature = "internal-checker")]
struct RejectedCell<'a> {
    row: &'a IntegerRow,
    point: Option<(usize, BigInt)>,
    value: BigInt,
}

#[cfg(feature = "internal-checker")]
impl RejectedCell<'_> {
    fn source_inputs(&self, parameters: usize, work: &mut usize) -> Option<IntegerInputs> {
        array_entry_point(self.row, self.point.as_ref(), parameters, work)
    }
}

#[cfg(feature = "internal-checker")]
fn array_entry_point(
    original: &IntegerRow, point: Option<&(usize, BigInt)>, parameters: usize, work: &mut usize,
) -> Option<IntegerInputs> {
    let mut row = realize_integer_row(original, point, 0..parameters, work)?;
    row.truncate(parameters);
    Some(IntegerInputs(vec![row]))
}

#[cfg(feature = "internal-checker")]
fn realize_integer_row(
    original: &IntegerRow, point: Option<&(usize, BigInt)>, axes: impl IntoIterator<Item = usize>, work: &mut usize,
) -> Option<IntegerRow> {
    charge_call_work(work, original.len().saturating_add(1))?;
    let mut row = original.clone();
    let restrict = |row: &mut IntegerRow, axis, value: &BigInt, work: &mut usize| {
        charge_call_work(work, row.equal_axes().len().saturating_add(1))?;
        row.charge_affine_replacement(axis, 1, work)?;
        charge_call_work(work, 0)?;
        row.replace_domain(axis, Rc::new(IntegerSet::singleton(value)));
        Some(())
    };
    // Existing row constraints still include hidden captures and aliases.
    // Restrict a concrete rejected cell first when one was selected.
    if let Some((axis, point)) = point {
        restrict(&mut row, *axis, point, work)?;
    }
    for axis in axes {
        charge_call_work(work, 1)?;
        let domain = row.get(axis)?;
        if domain.singleton_value().is_none() {
            let point = domain.extremes()?.0.clone();
            restrict(&mut row, axis, &point, work)?;
        }
    }
    Some(row)
}

#[cfg(feature = "internal-checker")]
struct FixedArrayObservationState<'cursor, 'claims> {
    work: usize,
    failures: Vec<Option<FixedArrayReturnFailure>>,
    applied: Vec<bool>,
    returned: Option<Vec<BigInt>>,
    exact_checks: Option<&'cursor mut [Option<FixedArrayCheck<'claims>>]>,
    symbolic_entries: Option<(usize, IntegerInputs)>,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
pub(super) struct FixedArrayCheck<'a> {
    pub(super) domain: &'a IntegerSet,
    pub(super) quantifier: FixedArrayQuantifier<&'a BigInt>,
    pub(super) relation: IntegerRelation,
    pub(super) expected: &'a BigInt,
}

#[cfg(feature = "internal-checker")]
impl FixedArrayCheck<'_> {
    fn selects(self, index: &BigInt) -> bool {
        match self.quantifier {
            FixedArrayQuantifier::ExplicitWitness(chosen) => chosen == index,
            FixedArrayQuantifier::All | FixedArrayQuantifier::FindWitness => self.domain.contains(index),
        }
    }

    pub(super) fn applicable(self) -> bool {
        !self.domain.is_empty() || matches!(self.quantifier, FixedArrayQuantifier::FindWitness)
    }
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
pub(super) struct FixedArraySymbolicCheck<'a> {
    pub(super) check: FixedArrayCheck<'a>,
    pub(super) enabled: bool,
    // A claim's original parameter domains, not the marginals of the
    // shared row union. None means the common entry applies as-is.
    pub(super) entry: Option<&'a [Vec<IntegerSet>]>,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
enum FixedArrayObservationMode<'a> {
    Symbolic(&'a [FixedArraySymbolicCheck<'a>]),
    Exact,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
struct FixedArrayObservation<'a, 'cursor, 'claims> {
    mode: FixedArrayObservationMode<'a>,
    state: &'a std::cell::RefCell<FixedArrayObservationState<'cursor, 'claims>>,
    startup_trace: Option<(&'a wosy_syntax::SourceIdentity, &'a super::checker_project::failure_search::SharedStartupTrace)>,
}

#[cfg(feature = "internal-checker")]
impl<'body, 'trace: 'body> ScopedAuthoredReturn<'body> for FixedArrayObservation<'trace, '_, '_> {
    const ENABLED: bool = false;
    const ALLOW_ORDINARY_INTEGER_LOCALS: bool = true;
    const OBSERVE_FIXED_ARRAY: bool = true;
    const REQUIRE_TOTAL_RETURN: bool = true;

    fn allows_extended_scalar_locals(self) -> bool { true }

    fn startup_trace(self) -> Option<(&'body wosy_syntax::SourceIdentity, super::checker_project::failure_search::SharedStartupTrace)> {
        self.startup_trace.map(|(source, trace)| (source, Rc::clone(trace)))
    }

    fn take_fixed_array_entries(self) -> Option<(usize, IntegerInputs)> {
        match self.mode {
            FixedArrayObservationMode::Symbolic(_) => self.state.borrow_mut().symbolic_entries.take(),
            FixedArrayObservationMode::Exact => None,
        }
    }

    fn at(
        self, _: &FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &ScalarType,
        _: &IntegerRoots<'_>, _: &IntegerInputs,
    ) -> Option<&'body BigInt> { None }

    fn observe_fixed_array(
        self, calls: &'body FunctionCallSites, slot: FinalOutputSlot, ty: &ScalarType,
        roots: &IntegerRoots<'body>, path: &IntegerInputs,
    ) -> Option<()> {
        use super::checker_directive::CheckerSnapshotNode;
        use super::reference::CheckerArrayReturn;
        let ScalarType::Array { element, length, .. } = ty else { return None; };
        let structure = &calls.structure;
        let (shape, captured) = match structure.checker_array_returns.get(&slot.expression)? {
            CheckerArrayReturn::Constructor(shape) => (shape, false),
            CheckerArrayReturn::Local { constructor } => (structure.checker_snapshot_locals.get(constructor)?.as_ref(), true),
        };
        let CheckerSnapshotNode::Array(cells) = &shape.root else { return None; };
        if u64::try_from(cells.len()).ok()? != *length || cells.len() != shape.leaves.len()
            || path.is_unreachable()
        {
            return None;
        }
        let mut state = self.state.borrow_mut();
        match self.mode {
            FixedArrayObservationMode::Exact =>
                state.observe_exact(slot, path, roots, shape, cells, captured, element),
            FixedArrayObservationMode::Symbolic(checks) =>
                state.observe_symbolic(slot, checks, path, roots, shape, cells, captured, element),
        }
    }
}

#[cfg(feature = "internal-checker")]
enum FixedArrayRead<'a> {
    Literal(&'a BigInt),
    Axis(usize),
    Arithmetic(AuthoredIntegerOperation, IntegerCalculationOperand<'a>, IntegerCalculationOperand<'a>),
}

#[cfg(feature = "internal-checker")]
impl<'a> FixedArrayRead<'a> {
    fn prepare(
        roots: &IntegerRoots<'_>, leaf: &'a super::checker_directive::CheckerSnapshotLeaf,
        captured: bool, element: &ScalarType,
    ) -> Option<Self> {
        use super::checker_directive::CheckerSnapshotOperand;
        if &leaf.ty != element { return None; }
        let axis = |binding| {
            let (axis, actual) = roots.lookup(binding)?;
            (actual == element).then_some(Self::Axis(axis))
        };
        if captured { return axis(&leaf.capture); }
        match &leaf.operand {
            CheckerSnapshotOperand::Literal(value) => Some(Self::Literal(value)),
            CheckerSnapshotOperand::Binding(binding) => axis(binding),
            CheckerSnapshotOperand::Affine { source, operator, literal, source_on_left } => {
                let (operation, left, right) = checked_snapshot_operation(
                    roots, element, source, operator, literal, *source_on_left,
                )?;
                Some(Self::Arithmetic(operation, left, right))
            }
        }
    }

    fn exact_value(self, row: &IntegerRow, element: &ScalarType) -> Option<BigInt> {
        match self {
            Self::Literal(value) => Some(value.clone()),
            Self::Axis(axis) => row.get(axis)?.singleton_value().cloned(),
            Self::Arithmetic(operation, left, right) => {
                let (min, max) = super::typecheck::integer_bounds(element)?;
                match compute_row_integer_operation(row, operation, left, right, &min, &max)? {
                    ComputedRowInteger::Singleton(value) => Some(value),
                    ComputedRowInteger::Affine(..) => None,
                }
            }
        }
    }
}

#[cfg(feature = "internal-checker")]
impl FixedArrayObservationState<'_, '_> {
    fn observe_exact(
        &mut self, slot: FinalOutputSlot, path: &IntegerInputs,
        roots: &IntegerRoots<'_>, shape: &super::checker_directive::CheckerSnapshotShape,
        cells: &[super::checker_directive::CheckerSnapshotNode], captured: bool, element: &ScalarType,
    ) -> Option<()> {
        use super::checker_directive::CheckerSnapshotNode;
        let [row] = path.0.as_slice() else { return None; };
        let checks = self.exact_checks.take()?; // at most one real return
        let per_cell = checks.iter().try_fold(6usize, |cost, check| {
            cost.checked_add(1)?.checked_add(check.map_or(0, |check| check.domain.interval_count()))
        })?;
        charge_call_work(&mut self.work, cells.len().saturating_mul(per_cell).saturating_add(checks.len()))?;
        let mut returned = Vec::with_capacity(cells.len());
        for (index, cell) in cells.iter().enumerate() {
            let CheckerSnapshotNode::Leaf(leaf) = cell else { return None; };
            let leaf = shape.leaves.get(*leaf)?;
            let value = FixedArrayRead::prepare(roots, leaf, captured, element)?.exact_value(row, element)?;
            let proof_index = std::cell::OnceCell::new();
            for (open, failure) in checks.iter_mut().zip(&mut self.failures) {
                let Some(check) = open.filter(|check| check.selects(proof_index.get_or_init(|| BigInt::from(index))))
                    else { continue; };
                let passes = check.relation.accepts(value.cmp(check.expected));
                if matches!(check.quantifier, FixedArrayQuantifier::FindWitness) {
                    if passes { *open = None; }
                } else if !passes {
                    *failure = Some(FixedArrayReturnFailure {
                        cell: Some((index, value.clone())), span: leaf.span,
                        inputs: array_entry_point(row, None, roots.parameters, &mut self.work)?,
                    });
                    *open = None;
                }
            }
            // Materialize every cell for the caller, regardless of proof coverage.
            returned.push(value);
        }
        for (check, failure) in checks.iter().zip(&mut self.failures) {
            if check.is_some_and(|check| matches!(check.quantifier, FixedArrayQuantifier::FindWitness)) {
                *failure = Some(FixedArrayReturnFailure {
                    cell: None, span: slot.span,
                    inputs: array_entry_point(row, None, roots.parameters, &mut self.work)?,
                });
            }
        }
        self.returned = Some(returned);
        Some(())
    }

    fn observe_symbolic<'a>(
        &mut self, slot: FinalOutputSlot, checks: &[FixedArraySymbolicCheck<'_>], path: &IntegerInputs,
        roots: &IntegerRoots<'a>, shape: &'a super::checker_directive::CheckerSnapshotShape,
        cells: &[super::checker_directive::CheckerSnapshotNode], captured: bool, element: &ScalarType,
    ) -> Option<()> {
        use super::checker_directive::CheckerSnapshotNode;
        charge_call_work(&mut self.work, checks.len())?;
        let per_cell = checks.iter().try_fold(1usize, |cost, claim| {
            cost.checked_add(1)?.checked_add(claim.check.domain.interval_count())
        })?;
        charge_call_work(&mut self.work, cells.len().saturating_mul(per_cell))?;
        let mut claims = Vec::with_capacity(checks.len());
        for ((claim, prior), applied) in checks.iter().zip(&self.failures).zip(&mut self.applied) {
            let open = prior.is_none() && claim.enabled && claim.check.applicable();
            let inferred = matches!(claim.check.quantifier, FixedArrayQuantifier::FindWitness);
            let rows = if open && (inferred || claim.entry.is_some()) {
                Some(UnwitnessedArrayRows::new(&path.0, claim.entry, &mut self.work)?)
            } else { None };
            let open = open && rows.as_ref().is_none_or(|set| set.left != 0);
            *applied |= open;
            claims.push(FixedArraySymbolicClaim { check: claim.check, open, inferred, selected: false, rows });
        }
        for (index, cell) in cells.iter().enumerate() {
            let CheckerSnapshotNode::Leaf(leaf) = cell else { return None; };
            let leaf = shape.leaves.get(*leaf)?;
            let read = FixedArrayRead::prepare(roots, leaf, captured, element)?;
            let mut selected = 0usize;
            let proof_index = std::cell::OnceCell::new();
            for claim in &mut claims {
                claim.selected = claim.open && (!claim.inferred || claim.rows.as_ref()?.left != 0)
                    && claim.check.selects(proof_index.get_or_init(|| BigInt::from(index)));
                selected += usize::from(claim.selected);
            }
            match read {
                FixedArrayRead::Literal(value) if selected != 0 => {
                    for (claim, failure) in claims.iter_mut().zip(&mut self.failures) {
                        if !claim.selected { continue; }
                        if claim.check.relation.accepts(value.cmp(claim.check.expected)) {
                            if claim.inferred { claim.rows.as_mut()?.left = 0; }
                        } else if !claim.inferred {
                            if let Some(rows) = &claim.rows { charge_call_work(&mut self.work, rows.rows.len())?; }
                            let inputs = array_entry_point(claim.first_row(&path.0)?, None, roots.parameters, &mut self.work)?;
                            *failure = Some(FixedArrayReturnFailure { cell: Some((index, value.clone())), span: leaf.span, inputs });
                            claim.open = false;
                        }
                    }
                }
                FixedArrayRead::Axis(axis) if selected != 0 => {
                    charge_call_work(&mut self.work, path.0.len().saturating_mul(claims.len()))?;
                    for (row_index, row) in path.0.iter().enumerate() {
                        self.check_symbolic_row(&mut claims, (row_index, row), FixedArrayCellValue::Axis(axis, None),
                            (index, leaf.span), roots.parameters)?;
                    }
                }
                FixedArrayRead::Arithmetic(operation, left, right) => {
                    let (min, max) = super::typecheck::integer_bounds(&leaf.ty)?;
                    charge_call_work(&mut self.work, path.0.len().saturating_mul(5usize.saturating_add(
                        if selected == 0 { 0 } else { claims.len() }
                    )))?;
                    for (row_index, row) in path.0.iter().enumerate() {
                        // Validate on the canonical union row even if no active
                        // goal selects this cell. One computation feeds all claims.
                        let value = compute_row_integer_operation(row, operation, left, right, &min, &max)?;
                        if selected != 0 {
                            let evidence = match &value {
                                ComputedRowInteger::Singleton(value) => FixedArrayCellValue::Point(value),
                                ComputedRowInteger::Affine(axis, transform) => FixedArrayCellValue::Axis(*axis, Some(transform)),
                            };
                            self.check_symbolic_row(&mut claims, (row_index, row), evidence, (index, leaf.span), roots.parameters)?;
                        }
                    }
                }
                FixedArrayRead::Literal(_) | FixedArrayRead::Axis(_) => {}
            }
        }
        for (claim, failure) in claims.into_iter().zip(&mut self.failures) {
            if claim.open && claim.inferred {
                let rows = claim.rows.as_ref()?;
                if rows.left != 0 {
                    charge_call_work(&mut self.work, rows.rows.len())?;
                    let inputs = array_entry_point(claim.first_row(&path.0)?, None, roots.parameters, &mut self.work)?;
                    *failure = Some(FixedArrayReturnFailure { cell: None, span: slot.span, inputs });
                }
            }
        }
        Some(())
    }

    fn check_symbolic_row<'row>(
        &mut self, claims: &mut [FixedArraySymbolicClaim<'_, 'row>], (index, row): (usize, &'row IntegerRow),
        value: FixedArrayCellValue<'_>, cell: (usize, super::ByteSpan), parameters: usize,
    ) -> Option<()> {
        for (claim, failure) in claims.iter_mut().zip(&mut self.failures) {
            if claim.selected && claim.open {
                claim.observe(index, row, value, cell, failure, parameters, &mut self.work)?;
            }
        }
        Some(())
    }
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
enum FixedArrayCellValue<'a> {
    Point(&'a BigInt),
    Axis(usize, Option<&'a IntegerAffineTransform>),
}

#[cfg(feature = "internal-checker")]
struct FixedArraySymbolicClaim<'claim, 'row> {
    check: FixedArrayCheck<'claim>,
    open: bool,
    inferred: bool,
    selected: bool,
    rows: Option<UnwitnessedArrayRows<'row>>,
}

#[cfg(feature = "internal-checker")]
impl<'row> FixedArraySymbolicClaim<'_, 'row> {
    fn first_row<'a>(&'a self, path: &'row [IntegerRow]) -> Option<&'a IntegerRow> where 'row: 'a {
        match &self.rows {
            Some(rows) => rows.rows.iter().flatten().next().map(Cow::as_ref),
            None => path.first(),
        }
    }

    fn observe(
        &mut self, row_index: usize, canonical: &'row IntegerRow, value: FixedArrayCellValue<'_>,
        (index, span): (usize, super::ByteSpan), failure: &mut Option<FixedArrayReturnFailure>,
        parameters: usize, work: &mut usize,
    ) -> Option<()> {
        let row = if let Some(rows) = &self.rows {
            let Some(row) = rows.rows.get(row_index)?.as_ref() else { return Some(()); };
            row.as_ref()
        } else { canonical };
        let rejected = self.check.relation.complement();
        let rejected = match value {
            FixedArrayCellValue::Point(value) => {
                if self.inferred {
                    if !rejected.accepts(value.cmp(self.check.expected)) { self.rows.as_mut()?.remove(row_index); }
                    return Some(());
                }
                rejected.accepts(value.cmp(self.check.expected)).then(|| RejectedCell { row, point: None, value: value.clone() })
            }
            FixedArrayCellValue::Axis(axis, transform) => {
                let (relation, bound) = transform.map_or_else(
                    || (rejected, Cow::Borrowed(self.check.expected)), |transform| {
                        let (relation, bound) = transform.pull_back_cut(rejected, self.check.expected);
                        (relation, Cow::Owned(bound))
                    });
                let cut = FixedArrayCut { axis, relation, bound, transform };
                if self.inferred {
                    return self.rows.as_mut()?.retain_rejected(row_index, &cut, work);
                }
                cut.first_rejected(row, work)?
            }
        };
        if let Some(rejected) = rejected {
            let inputs = rejected.source_inputs(parameters, work)?;
            *failure = Some(FixedArrayReturnFailure { cell: Some((index, rejected.value)), span, inputs });
            self.open = false;
        }
        Some(())
    }
}

#[cfg(feature = "internal-checker")]
struct FixedArrayCut<'a> {
    axis: usize,
    relation: IntegerRelation,
    bound: Cow<'a, BigInt>,
    transform: Option<&'a IntegerAffineTransform>,
}

#[cfg(feature = "internal-checker")]
impl FixedArrayCut<'_> {
    fn first_rejected<'a>(&self, row: &'a IntegerRow, work: &mut usize) -> Option<Option<RejectedCell<'a>>> {
        let domain = row.get(self.axis)?;
        charge_call_work(work, domain.interval_count())?;
        Some(domain.first_comparison_point(self.relation, &self.bound).map(|point| {
            let value = self.transform.as_ref().map_or_else(|| point.clone(), |transform| transform.apply_point(point));
            RejectedCell { row, point: Some((self.axis, point.clone())), value }
        }))
    }
}

// These are the entries on one return path at which every candidate tested
// so far fails. Narrow each entry row with the same scalar cuts used to
// refute a specific cell; never take a cross-product of cell marginals.
#[cfg(feature = "internal-checker")]
struct UnwitnessedArrayRows<'a> {
    left: usize,
    rows: Vec<Option<Cow<'a, IntegerRow>>>,
}

#[cfg(feature = "internal-checker")]
impl<'a> UnwitnessedArrayRows<'a> {
    fn new(path: &'a [IntegerRow], entry: Option<&[Vec<IntegerSet>]>, work: &mut usize) -> Option<Self> {
        charge_call_work(work, path.len())?;
        let mut rows = Vec::with_capacity(path.len());
        let mut left = 0;
        'sources: for original in path {
            let mut row = Cow::Borrowed(original);
            let joined;
            let entry = match entry {
                None => None,
                Some([]) => { rows.push(None); continue; }
                Some([only]) => Some((0, only.as_slice())),
                Some(rectangles) => {
                    let axis = rectangles.first()?.len().checked_sub(1)?;
                    let mut suffixes = Vec::new();
                    'rectangles: for rectangle in rectangles {
                        let (last, prefix) = rectangle.split_last()?;
                        if prefix.len() != axis { return None; }
                        let mut partial = false;
                        for (index, domain) in prefix.iter().enumerate() {
                            let current = original.get(index)?;
                            charge_call_work(work, domain.interval_count().saturating_add(current.interval_count()))?;
                            match current.intersection(domain) {
                                IntegerIntersection::Empty => continue 'rectangles,
                                IntegerIntersection::Unchanged => {}
                                IntegerIntersection::Changed(_) => partial = true,
                            }
                        }
                        // Shared entry construction partitions every prefix
                        // coordinate by its active boxes. The last may be an
                        // exact union, never independent prefix marginals.
                        if partial { return None; }
                        suffixes.push(last);
                    }
                    if suffixes.is_empty() { rows.push(None); continue; }
                    charge_call_work(work, suffixes.iter().map(|domain| domain.interval_count())
                        .fold(suffixes.len(), usize::saturating_add))?;
                    joined = IntegerSet::union(suffixes);
                    Some((axis, std::slice::from_ref(&joined)))
                }
            };
            for (axis, entry) in entry.into_iter().flat_map(|(start, domains)|
                domains.iter().enumerate().map(move |(index, domain)| (start + index, domain))) {
                let domain = row.get(axis)?;
                charge_call_work(work, domain.interval_count().saturating_add(entry.interval_count()).saturating_add(1))?;
                match domain.intersection(entry) {
                    IntegerIntersection::Unchanged => {}
                    IntegerIntersection::Empty => { rows.push(None); continue 'sources; }
                    IntegerIntersection::Changed(set) => {
                        let copy = if matches!(row, Cow::Borrowed(_)) { row.len() } else { 0 };
                        charge_call_work(work, copy.saturating_add(row.equal_axes().len()))?;
                        row.charge_affine_replacement(axis, set.interval_count(), work)?;
                        charge_call_work(work, 0)?;
                        row.to_mut().replace_domain(axis, Rc::new(set));
                    }
                }
            }
            left += 1;
            rows.push(Some(row));
        }
        Some(Self { rows, left })
    }

    fn remove(&mut self, index: usize) {
        debug_assert!(self.rows[index].is_some());
        self.rows[index] = None;
        self.left -= 1;
    }

    fn retain_rejected(&mut self, index: usize, cut: &FixedArrayCut<'_>, work: &mut usize) -> Option<()> {
        if self.left == 0 { return Some(()); }
        let Some(row) = self.rows.get_mut(index)?.as_mut() else { return Some(()); };
        let domain = row.get(cut.axis)?;
        charge_call_work(work, domain.interval_count().saturating_mul(3).saturating_add(1))?;
        let remaining = domain.keep_relation(cut.relation, &cut.bound);
        if remaining.is_empty() {
            self.remove(index);
        } else if remaining != **domain {
            let copy = if matches!(row, Cow::Borrowed(_)) { row.len() } else { 0 };
            charge_call_work(work, copy.saturating_add(row.equal_axes().len()))?;
            row.charge_affine_replacement(cut.axis, remaining.interval_count(), work)?;
            charge_call_work(work, 0)?;
            row.to_mut().replace_domain(cut.axis, Rc::new(remaining));
        }
        Some(())
    }
}

#[cfg(all(test, feature = "internal-checker"))]
thread_local! {
    static ARRAY_RETURN_OBSERVATIONS: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

#[cfg(all(test, feature = "internal-checker"))]
pub(super) fn take_array_return_observations() -> (usize, usize) {
    ARRAY_RETURN_OBSERVATIONS.with(|observations| observations.replace((0, 0)))
}

#[cfg(feature = "internal-checker")]
pub(super) enum FixedArrayEntries<'a> {
    Common(&'a [CheckerPredicate]),
    Guarded { arity: usize, rectangles: &'a [Vec<IntegerSet>] },
}

/// Partition the union of independent, typed entry domains. A prefix
/// slice may carry only boxes active at that prefix; never merge marginal
/// axes of unrelated boxes. Work visits interval edges, not integer values.
#[cfg(feature = "internal-checker")]
fn fixed_array_entry_rows(arity: usize, rectangles: &[Vec<IntegerSet>], work: &mut usize) -> Option<IntegerInputs> {
    let sorted_work = |count: usize| count.saturating_mul((usize::BITS - count.leading_zeros() + 2) as usize);
    if arity == 0 || rectangles.iter().any(|domains| domains.len() != arity) { return None; }
    charge_call_work(work, rectangles.len().saturating_mul(arity))?;
    let initial = rectangles.iter().enumerate()
        .filter_map(|(index, domains)| (!domains.iter().any(IntegerSet::is_empty)).then_some(index))
        .collect::<Vec<_>>();
    if initial.is_empty() { return Some(IntegerInputs::default()); }
    enum Frame {
        Explore(Vec<usize>),
        Enter(IntegerSet, Vec<usize>),
        Exit,
    }
    let mut prefix = Vec::new();
    let mut pending = vec![Frame::Explore(initial)];
    let mut rows = Vec::new();
    while let Some(next) = pending.pop() {
        charge_call_work(work, 1)?;
        let ids = match next {
            Frame::Explore(ids) => ids,
            Frame::Enter(domain, ids) => {
                prefix.push(Rc::new(domain));
                pending.push(Frame::Exit);
                ids
            }
            Frame::Exit => { prefix.pop()?; continue; }
        };
        let axis = prefix.len();
        if axis.checked_add(1)? == arity {
            let intervals = ids.iter().try_fold(0usize, |total, &id|
                total.checked_add(rectangles.get(id)?.get(axis)?.interval_count()))?;
            charge_call_work(work, sorted_work(intervals).saturating_add(arity))?;
            let domain = IntegerSet::union(ids.iter().map(|&id| &rectangles[id][axis]));
            if domain.is_empty() { return None; }
            let mut cells = prefix.clone();
            cells.push(Rc::new(domain));
            rows.push(IntegerRow::new(cells));
            continue;
        }
        let mut events = Vec::new();
        for id in ids {
            for (low, high) in rectangles.get(id)?.get(axis)?.intervals() {
                events.push((low.clone(), id, true));
                events.push((high + 1, id, false));
            }
        }
        charge_call_work(work, sorted_work(events.len()))?;
        events.sort_unstable_by(|left, right| left.0.cmp(&right.0));
        let mut events = events.into_iter().peekable();
        let mut active = std::collections::BTreeSet::new();
        let mut start = None;
        // Group only identical active boxes. The represented coordinate
        // can be a disjoint union without combining their suffixes.
        let mut buckets = HashMap::<Vec<usize>, usize>::new();
        let mut slices = Vec::<(Vec<IntegerSet>, Vec<usize>)>::new();
        while let Some((edge, id, add)) = events.next() {
            if let Some(first) = start.replace(edge.clone()).filter(|_| !active.is_empty()) {
                charge_call_work(work, active.len().saturating_add(1))?;
                let ids = active.iter().copied().collect::<Vec<_>>();
                let domain = IntegerSet::closed_interval(first, &edge - 1)?;
                match buckets.entry(ids) {
                    std::collections::hash_map::Entry::Occupied(slot) => slices[*slot.get()].0.push(domain),
                    std::collections::hash_map::Entry::Vacant(slot) => {
                        slices.push((vec![domain], slot.key().clone()));
                        slot.insert(slices.len() - 1);
                    }
                }
            }
            let mut record = |id, add| if add { active.insert(id) } else { active.remove(&id) };
            if !record(id, add) { return None; }
            while events.peek().is_some_and(|event| event.0 == edge) {
                let (_, id, add) = events.next()?;
                if !record(id, add) { return None; }
            }
        }
        if !active.is_empty() { return None; }
        for (domains, ids) in slices.into_iter().rev() {
            charge_call_work(work, sorted_work(domains.len()))?;
            pending.push(Frame::Enter(IntegerSet::union(domains.iter()), ids));
        }
    }
    Some(IntegerInputs(rows))
}

#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn fixed_array_rectangle_union_has_exactly_one_row_for_each_covered_point() {
    let closed = |first: i16, last: i16| IntegerSet::closed_interval(first.into(), last.into()).unwrap();
    let first = closed(-2, 1).join(closed(5, 5));
    let second = closed(-1, 0).join(closed(2, 2));
    let rectangles = [
        vec![first, second],
        vec![closed(0, 4), closed(1, 2)],
        vec![closed(4, 7), closed(-2, 0)],
        vec![closed(1, 3), IntegerSet::default()],
        vec![closed(3, 4), closed(1, 2)],
        vec![closed(255, 255), closed(4, 4)],
    ];
    let mut work = 0;
    let rows = fixed_array_entry_rows(2, &rectangles, &mut work).unwrap();
    for x in -3..=256i16 {
        for y in -3..=5i16 {
            let [x, y] = [BigInt::from(x), BigInt::from(y)];
            let expected = rectangles.iter().any(|row| row[0].contains(&x) && row[1].contains(&y));
            let times = rows.0.iter().filter(|row| row[0].contains(&x) && row[1].contains(&y)).count();
            assert_eq!(times, usize::from(expected), "coverage at ({x}, {y})");
        }
    }
    assert!(fixed_array_entry_rows(2, &[vec![closed(1, 2), IntegerSet::default()]], &mut 0)
        .unwrap().is_unreachable());
    let mut almost_exhausted = FORMER_TRANSFER_CEILING - 3;
    assert_eq!(fixed_array_entry_rows(2, &rectangles, &mut almost_exhausted),
        fixed_array_entry_rows(2, &rectangles, &mut 0));
    assert!(almost_exhausted > FORMER_TRANSFER_CEILING);
}

/// Read-only consumer of the same prepared blocks, local capture axes and
/// branch partitions as ordinary scalar checking. No aggregate summary is issued.
#[cfg(feature = "internal-checker")]
pub(super) fn observe_fixed_array_returns(
    calls: &FunctionCallSites, result: &ScalarType, entry: FixedArrayEntries<'_>,
    checks: &[FixedArraySymbolicCheck<'_>], work: &mut usize,
) -> Option<Vec<ProofCoverage<Option<FixedArrayReturnFailure>>>> {
    if !matches!(result, ScalarType::Array { .. }) { return None; }
    charge_call_work(work, checks.len())?;
    let (entry_filter, symbolic_entries) = match entry {
        FixedArrayEntries::Common(filter) => (Some(filter), None),
        FixedArrayEntries::Guarded { arity, rectangles } =>
            (None, Some((arity, fixed_array_entry_rows(arity, rectangles, work)?))),
    };
    let fresh = || (0..checks.len()).map(|_| None).collect();
    let state = std::cell::RefCell::new(FixedArrayObservationState {
        work: *work, failures: fresh(), applied: vec![false; checks.len()], returned: None,
        exact_checks: None, symbolic_entries,
    });
    let observer = FixedArrayObservation { mode: FixedArrayObservationMode::Symbolic(checks), state: &state, startup_trace: None };
    #[cfg(test)]
    ARRAY_RETURN_OBSERVATIONS.with(|count| { let (symbolic, actual) = count.get(); count.set((symbolic + 1, actual)); });
    run_integer_callable::<false, false, _>(
        calls, Some(result), entry_filter, None, &mut [], None, None, None, false, observer,
    )?.ok()?;
    let state = state.into_inner();
    *work = state.work;
    Some(state.applied.into_iter().zip(state.failures).map(|(applied, failure)| {
        if applied { ProofCoverage::Applicable(failure) } else { ProofCoverage::NoApplicableInputs }
    }).collect())
}

/// One real entry and one canonical walk. The materialized value feeds the
/// caller and every applicable proof; failed proofs supply no authority.
#[cfg(feature = "internal-checker")]
pub(super) fn collect_exact_fixed_array_return<'claims>(
    calls: &FunctionCallSites, result: &ScalarType, arguments: &[&BigInt], checks: &mut [Option<FixedArrayCheck<'claims>>],
    work: &mut usize,
    startup_trace: Option<(&wosy_syntax::SourceIdentity, &super::checker_project::failure_search::SharedStartupTrace)>,
) -> Option<(Vec<BigInt>, Vec<Option<FixedArrayReturnFailure>>)> {
    let state = std::cell::RefCell::new(FixedArrayObservationState {
        work: *work, failures: (0..checks.len()).map(|_| None).collect(), applied: Vec::new(),
        returned: None, exact_checks: Some(checks), symbolic_entries: None,
    });
    let observer = FixedArrayObservation { mode: FixedArrayObservationMode::Exact, state: &state, startup_trace };
    #[cfg(test)]
    ARRAY_RETURN_OBSERVATIONS.with(|count| { let (symbolic, actual) = count.get(); count.set((symbolic, actual + 1)); });
    let ProofCoverage::Applicable(_) = run_integer_callable::<false, false, _>(
        calls, Some(result), None, None, &mut [], Some(arguments), None, None, false, observer,
    )?.ok()? else { return None; };
    let state = state.into_inner();
    *work = state.work;
    Some((state.returned?, state.failures))
}

#[cfg(feature = "internal-checker")]
pub(super) fn observe_arbitrary_integer_returns<'a>(
    calls: &'a FunctionCallSites,
    entry_filter: Option<&[CheckerPredicate]>,
) -> Option<Result<ProofCoverage<Vec<IntegerReturningPath<'a>>>, IntegerCheckFailure<'a>>> {
    observe_integer_returns_in_scope(calls, entry_filter, None, false, ())
}

#[cfg(feature = "internal-checker")]
pub(super) fn observe_unused_module_proof_returns<'a>(
    calls: &'a FunctionCallSites,
    entry_filter: Option<&[CheckerPredicate]>,
) -> Option<Result<ProofCoverage<Vec<IntegerReturningPath<'a>>>, IntegerCheckFailure<'a>>> {
    observe_integer_returns_in_scope(calls, entry_filter, None, true, ())
}

#[cfg(feature = "internal-checker")]
pub(super) fn is_result_pair_atom(ty: &ScalarType) -> bool {
    is_integer_type(ty) || matches!(ty, ScalarType::Bool | ScalarType::Char)
}

// The lowerer has one original terminal expression for each declared
// result. Extract the ordered complete group before interpreting any slot.
// A single expression projecting additional outputs is a different edge.
#[cfg(feature = "internal-checker")]
pub(super) fn direct_result_vector(
    calls: &FunctionCallSites, block: BlockOrdinal,
) -> Option<Vec<(&FinalOutputSlot, &ScalarType)>> {
    let structure = &calls.structure;
    let declared = &calls.boundary.results;
    let root_types = &calls.boundary.root_outputs;
    if declared.len() < 2 || declared.len() != root_types.len() { return None; }
    let items = &structure.blocks.get(block.0)?.items;
    let terminals = items.get(items.len().checked_sub(declared.len())? ..)?;
    terminals.iter().zip(root_types).zip(declared).enumerate()
        .map(|(index, ((item, root), result))| {
            let BlockItemKind::FinalOutput(slot) = &item.kind else { return None; };
            let ty = &result.ty;
            (root.output == index && slot.output == index && &root.ty == ty
                && is_result_pair_atom(ty)
                && structure.checked_types.expressions.get(&slot.expression) == Some(ty)
                && !calls.conditionals.contains_key(&slot.expression)
                && !structure.checker_direct_targets.contains_key(&slot.expression))
                .then_some((slot,ty))
        }).collect()
}

// The only conditional eligible here is the actual vector-return edge,
// not an arbitrary scalar expression with an if somewhere below it.
#[cfg(feature = "internal-checker")]
fn grouped_terminal_split(
    calls: &FunctionCallSites, block: BlockOrdinal, slot: FinalOutputSlot,
) -> Option<(OccurrenceOrdinal, BlockOrdinal, BlockOrdinal)> {
    let structure = &calls.structure;
    let region = structure.blocks.get(block.0)?;
    if region.unsafe_context || slot.output != 0
        || !matches!(region.items.last()?.kind, BlockItemKind::FinalOutput(last) if last == slot)
        || structure.edges.get(&(OccurrenceParent::Block(block), OccurrenceEdge::FinalOutput {
            item: slot.item, output: 0,
        })) != Some(&OccurrenceNode::Expression(slot.expression))
    {
        return None;
    }
    let projection = structure.conditional_output_projections.get(&slot.expression)?;
    if !projection.types.iter().eq(calls.boundary.results.iter().map(|slot| &slot.ty))
        || !region.final_outputs().copied().eq((0..projection.types.len()).map(|output|
            FinalOutputSlot { output, ..slot }))
    { return None; }
    let ConditionalRegion::Value { condition, then_block, else_block, resume, .. } =
        calls.conditionals.get(&slot.expression)? else { return None; };
    (resume == &slot.expression).then_some((*condition, *then_block, *else_block))
}

#[cfg(feature = "internal-checker")]
pub(super) fn ordinary_grouped_terminal_branches(calls: &FunctionCallSites) -> Option<HashSet<OccurrenceOrdinal>> {
    let mut terminal_branches = HashSet::new();
    let mut seen = HashSet::new();
    let mut pending = vec![calls.structure.root];
    while let Some(block) = pending.pop() {
        if !seen.insert(block) || calls.structure.blocks.get(block.0)?.unsafe_context { return None; }
        if direct_result_vector(calls, block).is_some() { continue; }
        let slot = *calls.structure.blocks.get(block.0)?.final_outputs().next()?;
        let (_, yes, no) = grouped_terminal_split(calls, block, slot)?;
        if !terminal_branches.insert(slot.expression) { return None; }
        pending.push(no);
        pending.push(yes);
    }
    Some(terminal_branches)
}

#[cfg(feature = "internal-checker")]
pub(super) fn direct_result_pair(calls: &FunctionCallSites) -> Option<[(&FinalOutputSlot, &ScalarType); 2]> {
    if calls.boundary.results.len() != 2 { return None; }
    direct_result_vector(calls,calls.structure.root)?.try_into().ok()
}

#[cfg(feature = "internal-checker")]
#[derive(Clone)]
enum GroupResultOrigin {
    Literal(BigInt),
    Parameter(usize),
    AffineParameter(usize,Rc<IntegerAffineTransform>),
}

#[cfg(feature = "internal-checker")]
fn grouped_entry<'a>(roots:&mut IntegerRoots<'a>, body:&'a FunctionCallSites,
    row:&mut IntegerRow) -> Option<()> {
    // Even a direct provider may have two terminal arms. Reuse the
    // same grouped cursor that owns both arms in a nested provider.
    roots.resumable_group_terminal = true;
    row.allow_wide_order = roots.parameters > 1
        && has_typed_lexical_order(&body.structure);
    let captures=&body.boundary.checker_group_entry_captures;
    if captures.is_empty() {return Some(());}
    let mut entry=(0..roots.parameters).collect::<Vec<_>>();
    for (index,id) in captures {
        let ty=roots.axes.get(*index)?.1;
        let snapshot=roots.axes.len();
        roots.add(id,ty);
        row.append_alias(*index,Rc::clone(row.get(*index)?));
        *entry.get_mut(*index)?=snapshot;
    }
    roots.grouped_entry_axes=Some(entry);
    Some(())
}

#[cfg(feature = "internal-checker")]
struct GroupedReturnLane {
    orders: Vec<difference_bounds::Arc>,
    entry: Vec<Rc<IntegerSet>>,
    values: Vec<GroupResultOrigin>,
    history: usize,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
struct CaptureGroupedReturn<'run>(&'run std::cell::RefCell<Vec<GroupedReturnLane>>);

#[cfg(feature = "internal-checker")]
impl<'a> ScopedAuthoredReturn<'a> for CaptureGroupedReturn<'_> {
    const ENABLED: bool = false;
    const ALLOW_ORDINARY_INTEGER_LOCALS: bool = true;
    const OBSERVE_RESULT_PAIR: bool = true;
    const OBSERVE_GROUPED_TERMINAL_SPLIT: bool = true;
    const REQUIRE_TOTAL_RETURN: bool = true;

    fn allows_extended_scalar_locals(self) -> bool { true }

    fn at(self, _: &FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &ScalarType,
        _: &IntegerRoots<'_>, _: &IntegerInputs) -> Option<&'a BigInt> { None }

    fn observe_result_pair(self,calls: &'a FunctionCallSites,block: BlockOrdinal,
        terminal: FinalOutputSlot,roots: &IntegerRoots<'a>,path: &IntegerInputs) -> Option<()> {
        let terminals = direct_result_vector(calls,block)?;
        if *terminals.first()?.0 != terminal { return None; }
        let mut receipts = self.0.borrow_mut();
        for row in &path.0 {
            let entry_axis=|index| roots.grouped_entry_axes.as_ref().map_or(index, |axes| axes[index]);
            let input_origin=|axis| {
                let canonical=row.canonical_axis(axis);
                (0..roots.parameters).find(|&index| row.canonical_axis(entry_axis(index))==canonical)
            };
            let outputs = terminals.iter().map(|(slot,ty)| {
                let axis_origin = |axis, transform: Option<&IntegerAffineTransform>| {
                    let canonical = row.canonical_axis(axis);
                    if let Some(input) = input_origin(canonical) {
                        return Some(match transform {
                            Some(map) if !map.identity_everywhere() =>
                                GroupResultOrigin::AffineParameter(input, Rc::new(IntegerAffineTransform::unit(map.reflected, map.offset.clone()))),
                            _ => GroupResultOrigin::Parameter(input),
                        });
                    }
                    if let Some(value) = row.get(axis)?.singleton_value() {
                        return Some(GroupResultOrigin::Literal(match transform {
                            Some(map) => map.apply_point(value),
                            None => value.clone(),
                        }));
                    }
                    let relation = row.affine_class(canonical)?;
                    let mapping = relation.member(canonical)?;
                    input_origin(relation.anchor).map(|input| GroupResultOrigin::AffineParameter(
                        input, transform.map_or_else(|| Rc::clone(mapping),
                            |outer| Rc::new(outer.compose(mapping))),
                    ))
                };
                if let Some(atom) = plain_typed_return(calls,slot,ty,roots) {
                    return match atom {
                        IntegerReturn::Const(value) => Some(GroupResultOrigin::Literal(value.clone())),
                        IntegerReturn::Alias(binding) => axis_origin(roots.lookup(binding)?.0,None),
                    };
                }
                // Every authored slot is evaluated, even if its caller will
                // not receive it. The same ordinary checked operation must
                // fit the reachable domain before a receipt can be published.
                let structure = &calls.structure;
                let (operator,[left,right]) =
                    structure.checker_integer_final_operations.get(&slot.expression)?;
                let operand = |at: &OccurrenceOrdinal| {
                    if structure.checked_types.expressions.get(at) != Some(*ty)
                        || structure.checker_contextual_occurrences.contains(at)
                    { return None; }
                    if let Some(value) = structure.checker_integer_literals.get(at) {
                        return Some((Some(value), None));
                    }
                    let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(*at)? else { return None; };
                    let (axis, actual) = roots.lookup(binding)?;
                    (actual == *ty).then_some((None,Some(axis)))
                };
                let (min,max) = super::typecheck::integer_bounds(ty)?;
                let operation = AuthoredIntegerOperation::checked(operator)?;
                match compute_row_integer_operation(row,operation,operand(left)?,operand(right)?,&min,&max)? {
                    ComputedRowInteger::Singleton(value) => Some(GroupResultOrigin::Literal(value)),
                    ComputedRowInteger::Affine(axis,map) => axis_origin(axis,Some(&map)),
                }
            }).collect::<Option<Vec<_>>>()?;
            let orders = if row.symbolic_order() {
                let axes=(0..roots.parameters).map(|index|(entry_axis(index),index,BigInt::default()))
                    .collect::<Vec<_>>();
                row.project_orders(&axes,&mut 0)?
            } else { Vec::new() };
            receipts.push(GroupedReturnLane {
                orders,
                entry: (0..roots.parameters).map(|index| row.get(entry_axis(index)).cloned()).collect::<Option<_>>()?,
                values: outputs,
                history: row.callable_history,
            });
        }
        Some(())
    }
}

/// A physical module initializer uses one concrete activation. It still
/// enters the ordinary requirement cursor, rather than substituting a pure
/// declaration recipe that could lose an effect or a narrowed continuation.
#[cfg(feature = "internal-checker")]
pub(super) fn capture_exact_grouped_requirements<'a>(
    body:&'a FunctionCallSites, arguments:&[&BigInt],
    startup:Option<(&'a wosy_syntax::SourceIdentity,super::checker_project::failure_search::SharedStartupTrace)>,
    sink:&mut dyn FnMut(IntegerCheckFailure<'a>),
) -> Option<(bool,Option<Vec<BigInt>>)> {
    let bindings=body.boundary.checker_parameter_bindings.as_deref()?;
    let formals=&body.boundary.parameters;
    if bindings.len()!=formals.len() || formals.len()!=arguments.len() { return None; }
    let mut roots=IntegerRoots {
        startup_trace:startup, ordinary_comparison_work:Some(0), ordinary_local_work:Some(0),
        allow_symbolic_history_locals:true,
        allow_ordinary_affine_overwrites:!body.assignments.is_empty(), ..IntegerRoots::default()
    };
    let domains=bindings.iter().zip(formals).zip(arguments).map(|((binding,formal),value)| {
        if !super::typecheck::integer_literal_fits_type(value,&formal.ty) { return None; }
        roots.add(binding,&formal.ty);
        Some(Rc::new(IntegerSet::singleton(value)))
    }).collect::<Option<Vec<_>>>()?;
    roots.parameters=roots.axes.len();
    let mut row=IntegerRow::new(domains);
    grouped_entry(&mut roots,body,&mut row)?;
    let mut cursor=IntegerBlockCursor::new(body.structure.root,roots.axes.len(),
        IntegerInputs(vec![row]));
    let retained=std::cell::RefCell::new(Vec::new());
    let mut failures=IntegerFailureCollection { continuation:IntegerRequirementContinuation::Empty,
        projected:None,allow_projected_calls:false,allow_contextual_local_transfers:false,sink };
    let progress=drive_integer_block::<false,true,_,false>(body,&mut roots,&mut cursor,None,None,
        &mut None,&mut Some(&mut failures),&mut &mut [][..],CaptureGroupedReturn(&retained),false,None,None,None)?;
    let values=match progress {
        IntegerControl::Continue(path) if path.is_unreachable()=>None,
        IntegerControl::Returned=>{
            let mut lanes=retained.into_inner();
            if lanes.len()!=1 { return None; }
            let GroupedReturnLane { entry,values,.. }=lanes.pop()?;
            Some(values.into_iter().map(|value| match value {
                GroupResultOrigin::Literal(value)=>Some(value),
                GroupResultOrigin::Parameter(index)=>Some(entry.get(index)?.singleton_value()?.clone()),
                GroupResultOrigin::AffineParameter(index,transform)=>
                    Some(transform.apply_point(entry.get(index)?.singleton_value()?)),
            }).collect::<Option<Vec<_>>>()?)
        },
        _=>return None,
    };
    Some((roots.reached_obligation,values))
}

#[cfg(feature = "internal-checker")]
pub(super) enum ResultPairTerm {
    Slot(usize),
    Literal(BigInt),
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
pub(super) enum ResultPairExit {
    Boolean(bool),
    Test(usize),
}

#[cfg(feature = "internal-checker")]
struct ResultPairTest {
    operands: [ResultPairTerm; 2],
    relation: IntegerRelation,
    exits: [ResultPairExit; 2],
    possible: u8,
}

#[cfg(feature = "internal-checker")]
pub(super) struct ResultPairBoolean {
    entry: ResultPairExit,
    tests: Vec<ResultPairTest>,
}

#[cfg(feature = "internal-checker")]
impl ResultPairBoolean {
    pub(super) fn new() -> Self {
        Self { entry: ResultPairExit::Boolean(false), tests: Vec::new() }
    }

    pub(super) fn set_entry(&mut self, entry: ResultPairExit) { self.entry = entry; }

    pub(super) fn push(
        &mut self, operands: [ResultPairTerm; 2], relation: IntegerRelation, exits: [ResultPairExit; 2],
    ) -> Option<ResultPairExit> {
        let possible = self.possible(exits[0])? | self.possible(exits[1])?;
        let id = self.tests.len();
        self.tests.push(ResultPairTest { operands, relation, exits, possible });
        Some(ResultPairExit::Test(id))
    }

    fn possible(&self, pc: ResultPairExit) -> Option<u8> {
        Some(match pc {
            ResultPairExit::Boolean(lane) => 1 << usize::from(lane),
            ResultPairExit::Test(index) => self.tests.get(index)?.possible,
        })
    }

    fn exact(&self, points: &[BigInt; 2], work: &mut usize) -> Option<bool> {
        let mut next = self.entry;
        loop {
            charge_call_work(work, 1)?;
            match next {
                ResultPairExit::Boolean(value) => return Some(value),
                ResultPairExit::Test(index) => {
                    let node = self.tests.get(index)?;
                    let [left, right] = node.operands.each_ref();
                    let result = node.relation.accepts(left.exact(points)?.cmp(right.exact(points)?));
                    next = node.exits[usize::from(result)];
                }
            }
        }
    }

    // The terminal mask changes reachability only of the report, not the
    // declaring proof. A condition and its continuation share the same row.
    fn visit(
        &self, row: &IntegerRow, outputs: &[PreparedPairValue<'_>; 2], selected: [bool; 2], work: &mut usize,
        accept: &mut dyn FnMut(Cow<'_, IntegerRow>, usize, &mut usize) -> Option<bool>,
    ) -> Option<bool> {
        let terminal_mask = u8::from(selected[0]) | (u8::from(selected[1]) << 1);
        let mut pending = vec![(Cow::Borrowed(row), self.entry)];
        enum Projection {
            Same,
            Separate(IntegerRow),
        }
        let mut projected = Vec::new();
        while let Some((row, pc)) = pending.pop() {
            charge_call_work(work, 1)?;
            let node = match pc {
                ResultPairExit::Boolean(value) => {
                    let lane = usize::from(value);
                    if selected[lane] && accept(row, lane, work)? { return Some(true); }
                    continue;
                }
                ResultPairExit::Test(index) => self.tests.get(index)?,
            };
            let [left, right] = node.operands.each_ref()
                .map(|term| PreparedPairValue::resolve(term, outputs));
            let atom = match (left?, right?) {
                (PreparedPairValue::Literal(left), PreparedPairValue::Literal(right)) => {
                    let lane = usize::from(node.relation.accepts(left.cmp(right)));
                    pending.push((row, node.exits[lane]));
                    continue;
                }
                (PreparedPairValue::Axis(axis), PreparedPairValue::Literal(bound)) =>
                    OrdinaryIntegerAtom::Literal(axis, node.relation, bound),
                (PreparedPairValue::Literal(bound), PreparedPairValue::Axis(axis)) =>
                    OrdinaryIntegerAtom::Literal(axis, node.relation.reversed(), bound),
                (PreparedPairValue::Axis(left), PreparedPairValue::Axis(right)) =>
                    OrdinaryIntegerAtom::Lexical([left, right], node.relation),
            };
            let lanes = [terminal_mask & self.possible(node.exits[0])? != 0,
                terminal_mask & self.possible(node.exits[1])? != 0];
            if !lanes[0] && !lanes[1] { continue; }
            let source = row.as_ref();
            let interrupted = IntegerInputs::visit_ordinary_atom::<true>(source, &atom, lanes, work, &mut |candidate, lane, work| {
                if projected.is_empty() {
                    if let ResultPairExit::Boolean(value) = node.exits[lane] {
                        let selected_lane = usize::from(value);
                        return if selected[selected_lane] { accept(candidate, selected_lane, work) } else { Some(false) };
                    }
                }
                charge_call_work(work, 1)?;
                let projection = match candidate {
                    Cow::Borrowed(original) if std::ptr::eq(original, source) => Projection::Same,
                    Cow::Borrowed(other) => {
                        charge_call_work(work, other.len())?;
                        Projection::Separate(other.clone())
                    }
                    Cow::Owned(other) => Projection::Separate(other),
                };
                projected.push((projection, node.exits[lane]));
                Some(false)
            })?;
            if interrupted { return Some(true); }
            let mut source = Some(row);
            let mut same = projected.iter().filter(|(row, _)| matches!(row, Projection::Same)).count();
            // Reverse the staging push to keep the exact source visitor's
            // first counterexample order across short-circuit decisions.
            for (projection, next) in projected.drain(..).rev() {
                let row = match projection {
                    Projection::Separate(row) => Cow::Owned(row),
                    Projection::Same => {
                        same = same.checked_sub(1)?;
                        if same == 0 { source.take()? }
                        else {
                            let original = source.as_ref()?;
                            charge_call_work(work, original.len())?;
                            (*original).clone()
                        }
                    }
                };
                pending.push((row, next));
            }
        }
        Some(false)
    }
}

#[cfg(feature = "internal-checker")]
pub(super) enum ResultPairClause {
    Literal(ResultSlotLiteral),
    Joint { predicate: ResultPairBoolean, slot: Option<usize> },
}

#[cfg(feature = "internal-checker")]
pub(super) struct ResultSlotLiteral {
    pub(super) slot: usize,
    pub(super) relation: IntegerRelation,
    pub(super) bound: BigInt,
}

#[cfg(feature = "internal-checker")]
impl ResultPairClause {
    fn slot(&self) -> Option<usize> {
        match self {
            Self::Literal(literal) => Some(literal.slot),
            Self::Joint { slot, .. } => *slot,
        }
    }

    pub(super) fn literal(&self) -> Option<&ResultSlotLiteral> {
        let Self::Literal(literal) = self else { return None; };
        Some(literal)
    }
}

#[cfg(feature = "internal-checker")]
pub(super) struct ResultPairProof {
    pub(super) terminal: ResultPairClause,
    pub(super) show: Option<(super::ByteSpan, ResultPairClause)>,
    pub(super) same_literal: bool,
}

#[cfg(feature = "internal-checker")]
impl ResultPairProof {
    fn legacy(&self) -> Option<(&ResultSlotLiteral, Option<(super::ByteSpan, &ResultSlotLiteral)>)> {
        let show = match &self.show {
            Some((span, claim)) => Some((*span, claim.literal()?)),
            None => None,
        };
        Some((self.terminal.literal()?, show))
    }
}

#[cfg(feature = "internal-checker")]
pub(super) struct ResultPairFailure<'a> {
    pub(super) step: Option<super::ByteSpan>,
    pub(super) source_slot: Option<usize>,
    pub(super) witness: Option<SymbolicResultPairWitness<'a>>,
}

#[cfg(feature = "internal-checker")]
pub(super) enum SymbolicResultPairWitness<'a> {
    Literal(SymbolicLiteralFailure<'a>),
    Joint {
        spans: [super::ByteSpan; 2],
        values: [BigInt; 2],
        entry: IntegerInputs,
        axes: Vec<(&'a ReferenceBindingId, &'a ScalarType)>,
    },
}

#[cfg(feature = "internal-checker")]
pub(super) struct ResultPairCheck<'a, 'body> {
    pub(super) proof: &'a ResultPairProof,
    pub(super) admitted: bool,
    pub(super) failure: Option<ResultPairFailure<'body>>,
}

#[cfg(feature = "internal-checker")]
pub(super) enum ResultPairEntry<'a> {
    Exact(&'a [&'a BigInt]),
    Symbolic(&'a [CheckerPredicate]),
}

#[cfg(feature = "internal-checker")]
struct ResultPairState<'plan, 'a, 'checks> {
    checks: &'checks mut [ResultPairCheck<'plan, 'a>],
    legacy: [Vec<SymbolicLiteralCheck<'plan, 'a>>; 2],
    exact: bool,
    returned: Option<[BigInt; 2]>,
    observed: bool,
    work: usize,
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
struct ResultPairSink<'plan, 'body, 'checks, 'run>(&'run std::cell::RefCell<ResultPairState<'plan, 'body, 'checks>>);

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
enum PreparedPairValue<'a> {
    Axis(usize),
    Literal(&'a BigInt),
}

#[cfg(feature = "internal-checker")]
impl<'a> PreparedPairValue<'a> {
    fn resolve(term: &'a ResultPairTerm, outputs: &[Self; 2]) -> Option<Self> {
        match term {
            ResultPairTerm::Slot(slot) => outputs.get(*slot).copied(),
            ResultPairTerm::Literal(value) => Some(Self::Literal(value)),
        }
    }

    fn point<'row>(&'row self, row: &'row IntegerRow) -> Option<&'row BigInt> {
        match self {
            Self::Literal(value) => Some(value),
            Self::Axis(axis) => row.get(*axis)?.singleton_value(),
        }
    }
}

#[cfg(feature = "internal-checker")]
impl ResultPairTerm {
    fn exact<'a>(&'a self, points: &'a [BigInt; 2]) -> Option<&'a BigInt> {
        match self {
            Self::Slot(slot) => points.get(*slot),
            Self::Literal(value) => Some(value),
        }
    }
}

#[cfg(feature = "internal-checker")]
fn visit_pair_constant(
    row: &IntegerRow, value: bool, selected: [bool; 2], work: &mut usize,
    accept: &mut dyn FnMut(Cow<'_, IntegerRow>, usize, &mut usize) -> Option<bool>,
) -> Option<bool> {
    if selected[value as usize] { accept(Cow::Borrowed(row), value as usize, work) } else { Some(false) }
}

#[cfg(feature = "internal-checker")]
impl ResultPairProof {
    fn exact_failure(&self, points: &[BigInt; 2], work: &mut usize) -> Option<Option<ResultPairFailure<'static>>> {
        if let Some((terminal, show)) = self.legacy() {
            // Legacy exact comparisons were already prepaid by enrollment.
            let order = if let Some((span, show)) = show {
                let order = points.get(show.slot)?.cmp(&show.bound);
                if !show.relation.accepts(order) {
                    return Some(Some(ResultPairFailure { step: Some(span), source_slot: Some(show.slot), witness: None }));
                }
                if self.same_literal { order } else { points.get(terminal.slot)?.cmp(&terminal.bound) }
            } else {
                points.get(terminal.slot)?.cmp(&terminal.bound)
            };
            return Some((!terminal.relation.accepts(order)).then_some(ResultPairFailure {
                step: None, source_slot: Some(terminal.slot), witness: None,
            }));
        }
        for (clause, step) in self.clauses() {
            let valid = match clause {
                ResultPairClause::Literal(literal) => {
                    charge_call_work(work, 1)?;
                    literal.relation.accepts(points.get(literal.slot)?.cmp(&literal.bound))
                }
                ResultPairClause::Joint { predicate, .. } => predicate.exact(points, work)?,
            };
            if !valid {
                return Some(Some(ResultPairFailure { step, source_slot: clause.slot(), witness: None }));
            }
        }
        Some(None)
    }

    fn clauses(&self) -> impl Iterator<Item = (&ResultPairClause, Option<super::ByteSpan>)> {
        self.show.as_ref().into_iter().map(|(span, claim)| (claim, Some(*span)))
            .chain(std::iter::once((&self.terminal, None)))
    }
}

#[cfg(feature = "internal-checker")]
impl<'body> ScopedAuthoredReturn<'body> for ResultPairSink<'_, 'body, '_, '_> {
    const ENABLED: bool = false;
    const ALLOW_ORDINARY_INTEGER_LOCALS: bool = true;
    const OBSERVE_RESULT_PAIR: bool = true;
    const REQUIRE_TOTAL_RETURN: bool = true;

    fn allows_extended_scalar_locals(self) -> bool { true }

    fn at(
        self, _: &FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &ScalarType,
        _: &IntegerRoots<'_>, _: &IntegerInputs,
    ) -> Option<&'body BigInt> { None }

    fn observe_result_pair(
        self, calls: &'body FunctionCallSites, block: BlockOrdinal, slot: FinalOutputSlot,
        roots: &IntegerRoots<'body>, path: &IntegerInputs,
    ) -> Option<()> {
        if block != calls.structure.root { return None; }
        let [(first, first_ty), (second, second_ty)] = direct_result_pair(calls)?;
        if *first != slot { return None; }
        let prepare = |slot, ty| match plain_typed_return(calls, slot, ty, roots)? {
            IntegerReturn::Const(value) => Some(PreparedPairValue::Literal(value)),
            IntegerReturn::Alias(binding) => Some(PreparedPairValue::Axis(roots.lookup(binding)?.0)),
        };
        let values = [prepare(first, first_ty)?, prepare(second, second_ty)?];
        let spans = [first.span, second.span];
        let points = |row: &IntegerRow| Some([values[0].point(row)?.clone(), values[1].point(row)?.clone()]);
        let mut state = self.0.borrow_mut();
        let ResultPairState { checks, legacy, exact, returned, observed, work } = &mut *state;
        if *observed { return None; }
        *observed = true;
        if *exact {
            let [row] = path.0.as_slice() else { return None; };
            let points = points(row)?;
            for check in checks.iter_mut().filter(|check| check.admitted) {
                check.failure = check.proof.exact_failure(&points, work)?;
            }
            *returned = Some(points);
            return Some(());
        }
        let mut literal_work = 0;
        for ((slot, value), bucket) in [(*first, values[0]), (*second, values[1])].into_iter().zip(legacy) {
            if bucket.is_empty() { continue; }
            // Retain the exact original batched symbolic accounting and
            // witness selection for every prior single-slot obligation.
            let value = match value {
                PreparedPairValue::Literal(value) => IntegerReturn::Const(value),
                PreparedPairValue::Axis(axis) => IntegerReturn::Alias(roots.axes.get(axis)?.0),
            };
            let mut observed = BatchedLiteralEvidence { returned: false, work: literal_work, pending: bucket.len(), checks: bucket };
            observe_batched_literal_returns::<false, true>(&mut observed, slot, value, roots, path)?;
            literal_work = observed.work;
        }
        for check in checks.iter_mut().filter(|check| check.admitted && check.proof.legacy().is_none()) {
            for (clause, step) in check.proof.clauses() {
                let mut found = None;
                let mut accept = |row: Cow<'_, IntegerRow>, _: usize, work: &mut usize| {
                    let selected = values.iter().filter_map(|value| match *value {
                        PreparedPairValue::Axis(axis) => Some(axis),
                        PreparedPairValue::Literal(_) => None,
                    });
                    let mut realized = realize_integer_row(row.as_ref(), None, (0..roots.parameters).chain(selected), work)?;
                    let returned = points(&realized)?;
                    realized.truncate(roots.parameters);
                    found = Some(SymbolicResultPairWitness::Joint { spans, values: returned, entry: IntegerInputs(vec![realized]),
                        axes: roots.axes[..roots.parameters].to_vec() });
                    Some(true)
                };
                for row in &path.0 {
                    let stopped = match clause {
                        ResultPairClause::Joint { predicate, .. } => predicate.visit(row, &values, [true, false], work, &mut accept)?,
                        ResultPairClause::Literal(literal) => {
                            charge_call_work(work, 1)?;
                            match *values.get(literal.slot)? {
                                PreparedPairValue::Literal(value) => visit_pair_constant(row,
                                    literal.relation.accepts(value.cmp(&literal.bound)), [true, false], work, &mut accept)?,
                                PreparedPairValue::Axis(axis) => IntegerInputs::visit_ordinary_atom::<true>(row,
                                    &OrdinaryIntegerAtom::Literal(axis, literal.relation, &literal.bound),
                                    [true, false], work, &mut accept)?,
                            }
                        }
                    };
                    if stopped { break; }
                }
                if found.is_some() {
                    check.failure = Some(ResultPairFailure { step, source_slot: clause.slot(), witness: found });
                    break;
                }
            }
        }
        Some(())
    }
}

#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn joint_result_proof_stops_before_budgeting_later_comparison_rows() {
    let left = IntegerSet::closed_interval(0u8.into(), 7u8.into()).unwrap();
    let right = IntegerSet::closed_interval(0u8.into(), 200u8.into()).unwrap();
    let inputs = IntegerInputs::from_cells(vec![vec![Rc::new(left), Rc::new(right)]]);
    let relation = IntegerRelation::from_operator(&BinaryOperator::NotEqual).unwrap();
    let mut exhaustive_work = 0;
    let _ = inputs.ordinary_comparison([0, 1], relation, [true, false], &mut exhaustive_work).unwrap();
    let mut work = FORMER_TRANSFER_CEILING - exhaustive_work + 1;
    let mut predicate = ResultPairBoolean::new();
    let branch = predicate.push([ResultPairTerm::Slot(0), ResultPairTerm::Slot(1)], relation,
        [ResultPairExit::Boolean(false), ResultPairExit::Boolean(true)]).unwrap();
    predicate.set_entry(branch);
    let [row] = inputs.0.as_slice() else { panic!("one independent input row"); };
    let mut observed = 0;
    let stopped = predicate.visit(row, &[PreparedPairValue::Axis(0), PreparedPairValue::Axis(1)],
        [true, false], &mut work, &mut |rejected, lane, _| {
            observed += 1;
            assert_eq!(lane, 0);
            assert_eq!(rejected[0].singleton_value(), Some(&BigInt::ZERO));
            assert_eq!(rejected[1].singleton_value(), Some(&BigInt::ZERO));
            Some(true)
        });
    assert_eq!(stopped, Some(true));
    assert_eq!(observed, 1);
    assert!(work < FORMER_TRANSFER_CEILING);
}

#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn joint_result_proof_exact_legacy_checks_do_not_charge_symbolic_row_work() {
    let equal = IntegerRelation::from_operator(&BinaryOperator::Equal).unwrap();
    let literal = |value: u8| ResultPairClause::Literal(ResultSlotLiteral { slot: 1, relation: equal, bound: value.into() });
    let span = super::ByteSpan::new(2, 3);
    let plan = ResultPairProof { terminal: literal(1), show: Some((span, literal(1))), same_literal: true };
    let mut work = FORMER_TRANSFER_CEILING;
    assert!(matches!(plan.exact_failure(&[3u8.into(), 1u8.into()], &mut work), Some(None)));
    let Some(Some(failed)) = plan.exact_failure(&[9u8.into(), 0u8.into()], &mut work) else { panic!("failed show"); };
    assert_eq!(failed.step, Some(span));
    assert_eq!(failed.source_slot, Some(1));
    assert!(failed.witness.is_none());
    assert_eq!(work, FORMER_TRANSFER_CEILING);
}

#[cfg(feature = "internal-checker")]
pub(super) fn collect_result_pair_proofs<'a>(
    calls: &'a FunctionCallSites, entry: ResultPairEntry<'_>, checks: &mut [ResultPairCheck<'_, 'a>], work: &mut usize,
) -> Option<(bool, Option<[BigInt; 2]>)> {
    let (exact, filter) = match entry {
        ResultPairEntry::Exact(arguments) => (Some(arguments), None),
        ResultPairEntry::Symbolic(filter) => (None, Some(filter)),
    };
    let mut legacy = [Vec::new(), Vec::new()];
    if exact.is_none() {
        for check in checks.iter().filter(|check| check.admitted) {
            if let Some((goal, show)) = check.proof.legacy() {
                for literal in show.into_iter().map(|(_, literal)| literal).chain(std::iter::once(goal)) {
                    legacy.get_mut(literal.slot)?.push(SymbolicLiteralCheck {
                        relation: literal.relation, bound: &literal.bound, failure: None,
                    });
                }
            }
        }
    }
    let observed = std::cell::RefCell::new(ResultPairState {
        checks, legacy, exact: exact.is_some(), returned: None, observed: false, work: *work,
    });
    #[cfg(test)]
    INTEGER_OBSERVATIONS.with(|count| { let (symbolic, actual) = count.get();
        count.set((symbolic + usize::from(exact.is_none()), actual + usize::from(exact.is_some()))); });
    let first = &calls.boundary.results.first()?.ty;
    let coverage = run_integer_callable::<false, false, _>(calls, Some(first), filter, None, &mut [],
        exact, None, None, false, ResultPairSink(&observed))?.ok()?;
    let state = observed.into_inner();
    *work = state.work;
    if !state.exact && state.observed {
        let mut results = state.legacy.map(Vec::into_iter);
        for check in state.checks.iter_mut().filter(|check| check.admitted) {
            if let Some((terminal, show)) = check.proof.legacy() {
                let shown = if let Some((step, show)) = show {
                    results.get_mut(show.slot)?.next()?.failure.map(|witness| ResultPairFailure {
                        step: Some(step), source_slot: Some(show.slot), witness: Some(SymbolicResultPairWitness::Literal(witness)),
                    })
                } else { None };
                let terminal_verdict = results.get_mut(terminal.slot)?.next()?.failure;
                check.failure = shown.or_else(|| terminal_verdict.map(|witness| ResultPairFailure {
                    step: None, source_slot: Some(terminal.slot), witness: Some(SymbolicResultPairWitness::Literal(witness)),
                }));
            }
        }
    }
    match coverage {
        ProofCoverage::Applicable(_) if state.observed => Some((true, state.returned)),
        ProofCoverage::NoApplicableInputs if exact.is_none() && !state.observed => Some((false, None)),
        _ => None,
    }
}

#[cfg(all(test, feature = "internal-checker"))]
thread_local! {
    static INTEGER_OBSERVATIONS: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

#[cfg(all(test, feature = "internal-checker"))]
pub(super) fn take_integer_observations() -> (usize, usize) {
    INTEGER_OBSERVATIONS.with(|observations| observations.replace((0, 0)))
}

fn observe_integer_returns_in_scope<'a, Authored: ScopedAuthoredReturn<'a>>(
    calls: &'a FunctionCallSites,
    entry_filter: Option<&[CheckerPredicate]>,
    exact_arguments: Option<&[&BigInt]>,
    proof_reflexive_branches: bool,
    authored_return: Authored,
) -> Option<Result<ProofCoverage<Vec<IntegerReturningPath<'a>>>, IntegerCheckFailure<'a>>> {
    let tail = integer_tail_type(calls)?;
    observe_typed_scalar_returns(calls, tail, entry_filter, exact_arguments, proof_reflexive_branches, authored_return)
}

fn observe_typed_scalar_returns<'a, Authored: ScopedAuthoredReturn<'a>>(
    calls: &'a FunctionCallSites, tail: &'a ScalarType, entry_filter: Option<&[CheckerPredicate]>,
    exact_arguments: Option<&[&BigInt]>, proof_reflexive_branches: bool, authored_return: Authored,
) -> Option<Result<ProofCoverage<Vec<IntegerReturningPath<'a>>>, IntegerCheckFailure<'a>>> {
    #[cfg(all(test, feature = "internal-checker"))]
    INTEGER_OBSERVATIONS.with(|observations| {
        let (arbitrary, actual) = observations.get();
        observations.set(if exact_arguments.is_some() { (arbitrary, actual + 1) } else { (arbitrary + 1, actual) });
    });
    let mut paths = Vec::new();
    match run_integer_callable::<false, false, _>(calls, Some(tail), entry_filter, Some(&mut paths), &mut [], exact_arguments, None, None, proof_reflexive_branches, authored_return)? {
        Ok(ProofCoverage::Applicable(_)) if !paths.is_empty() => {
            Some(Ok(ProofCoverage::Applicable(paths)))
        }
        Ok(ProofCoverage::Applicable(_)) => None,
        Ok(ProofCoverage::NoApplicableInputs) => Some(Ok(ProofCoverage::NoApplicableInputs)),
        Err(failure) => Some(Err(failure)),
    }
}

#[cfg(feature = "internal-checker")]
pub(super) fn collect_exact_integer_return_requirements<'a>(
    calls: &'a FunctionCallSites, expected: &ScalarType, arguments: &[&BigInt],
    sink: &mut dyn FnMut(IntegerCheckFailure<'a>),
) -> Option<(bool, BigInt)> {
    #[derive(Clone, Copy)]
    struct ExactReturn<'a>(&'a std::cell::RefCell<Option<BigInt>>);

    impl<'body> ScopedAuthoredReturn<'body> for ExactReturn<'_> {
        const ENABLED: bool = false;
        const OBSERVE_RETURN: bool = true;
        const REQUIRE_TOTAL_RETURN: bool = true;

        fn at(
            self, _: &FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &ScalarType,
            _: &IntegerRoots<'_>, _: &IntegerInputs,
        ) -> Option<&'body BigInt> {
            None
        }

        fn observe_return(
            self, _: FinalOutputSlot, value: IntegerReturn<'body>, roots: &IntegerRoots<'body>, path: &IntegerInputs,
        ) -> Option<()> {
            let value = match value {
                IntegerReturn::Const(value) => value,
                IntegerReturn::Alias(binding) => path.singleton_at(roots.lookup(binding)?.0)?,
            };
            let mut returned = self.0.borrow_mut();
            if let Some(earlier) = returned.as_ref() {
                return (earlier == value).then_some(());
            }
            *returned = Some(value.clone());
            Some(())
        }
    }

    let tail = integer_tail_type(calls).filter(|tail| *tail == expected)?;
    let mut failures = IntegerFailureCollection {
        continuation: IntegerRequirementContinuation::Empty, projected: None, allow_projected_calls: false, allow_contextual_local_transfers: false, sink,
    };
    let returned = std::cell::RefCell::new(None);
    let ProofCoverage::Applicable(active) = run_integer_callable::<false, true, _>(
        calls, Some(tail), None, None, &mut [], Some(arguments), None,
        Some(&mut failures), false, ExactReturn(&returned),
    )?.ok()? else { return None; };
    Some((active, returned.into_inner()?))
}

#[cfg(feature = "internal-checker")]
pub(super) fn pure_affine_proof_body(calls: &FunctionCallSites) -> bool {
    let structure = &calls.structure;
    structure.checker_has_affine_scalar_local && !structure.checker_has_finite_scalar_local
        && structure.checker_directives.is_empty()
        && !structure.has_ordinary_contextual_places() && !structure.checker_has_bool_contextual_declaration
        && structure.checker_selected_snapshots.is_empty()
        && calls.call_occurrences.is_empty() && calls.allocation_length_calls.is_empty() && calls.assignments.is_empty()
        && matches!(calls.boundary.parameters.as_slice(), [parameter]
            if integer_tail_type(calls) == Some(&parameter.ty))
}

#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy)]
struct PureAffineReturn;

#[cfg(feature = "internal-checker")]
impl<'a> ScopedAuthoredReturn<'a> for PureAffineReturn {
    const ENABLED: bool = false;
    const ALLOW_ORDINARY_INTEGER_LOCALS: bool = true;
    const REQUIRE_TOTAL_RETURN: bool = true;

    fn allows_extended_scalar_locals(self) -> bool { true }

    fn at(
        self, _: &FunctionCallSites, _: BlockOrdinal, _: FinalOutputSlot, _: &ScalarType,
        _: &IntegerRoots<'_>, _: &IntegerInputs,
    ) -> Option<&'a BigInt> {
        None
    }
}

pub(super) fn exact_integer_return_at_entry(
    calls: &FunctionCallSites,
    expected: &ScalarType,
    arguments: &[&BigInt],
) -> Option<BigInt> {
    let value=exact_integer_return_at_entry_mode(calls, expected, arguments, ());
    #[cfg(feature = "internal-checker")]
    let value=value.or_else(|| exact_pure_integer_tree_return(calls,expected,arguments).map(|(value,_)|value));
    value
}

#[cfg(feature = "internal-checker")]
pub(super) fn exact_named_pure_affine_return_at_entry(
    calls: &FunctionCallSites, expected: &ScalarType, arguments: &[&BigInt],
) -> Option<BigInt> {
    exact_integer_return_at_entry_mode(calls, expected, arguments, PureAffineReturn)
}

#[cfg(feature = "internal-checker")]
pub(super) fn exact_named_literal_return_at_entry(
    calls: &FunctionCallSites, expected: &ScalarType, arguments: &[&BigInt],
) -> Option<BigInt> {
    let tail = closed_literal_tail_type(calls, expected)?;
    exact_typed_leaf_return_at_entry(calls, tail, arguments, PureAffineReturn)
}

fn exact_integer_return_at_entry_mode<'a, Authored: ScopedAuthoredReturn<'a>>(
    calls: &'a FunctionCallSites, expected: &ScalarType, arguments: &[&BigInt], mode: Authored,
) -> Option<BigInt> {
    let tail = integer_tail_type(calls).filter(|tail| *tail == expected)?;
    exact_typed_leaf_return_at_entry(calls, tail, arguments, mode)
}

fn exact_typed_leaf_return_at_entry<'a, Authored: ScopedAuthoredReturn<'a>>(
    calls: &'a FunctionCallSites, tail: &'a ScalarType, arguments: &[&BigInt], mode: Authored,
) -> Option<BigInt> {
    let ProofCoverage::Applicable(paths) = observe_typed_scalar_returns(calls, tail, None, Some(arguments), false, mode)?.ok()?
        else { return None; };
    let (first, rest) = paths.split_first()?;
    let value = first.singleton_return()?;
    rest.iter().all(|path| path.singleton_return() == Some(value)).then(|| value.clone())
}

#[cfg(test)]
pub(super) fn check_integer_return_bound<'a>(
    calls: &'a FunctionCallSites,
    operator: &BinaryOperator,
    bound: &BigInt,
) -> Option<Result<bool, IntegerCheckFailure<'a>>> {
    match check_integer_return_bound_in_scope(calls, operator, bound, None, None)? {
        Ok(ProofCoverage::Applicable(holds)) => Some(Ok(holds)),
        Ok(ProofCoverage::NoApplicableInputs) => None,
        Err(failure) => Some(Err(failure)),
    }
}

#[cfg(test)]
pub(super) fn check_integer_return_bound_where<'a>(
    calls: &'a FunctionCallSites,
    operator: &BinaryOperator,
    bound: &BigInt,
    entry_filter: &[CheckerPredicate],
) -> Option<Result<ProofCoverage<bool>, IntegerCheckFailure<'a>>> {
    check_integer_return_bound_in_scope(calls, operator, bound, Some(entry_filter), None)
}

pub(super) fn check_integer_return_bound_with_shows<'a>(
    calls: &'a FunctionCallSites,
    operator: &BinaryOperator,
    bound: &BigInt,
    entry_filter: Option<&[CheckerPredicate]>,
    proof: &IntegerShowProof<'_>,
) -> Option<Result<ProofCoverage<bool>, IntegerCheckFailure<'a>>> {
    check_integer_return_bound_in_scope(calls, operator, bound, entry_filter, Some(proof))
}

fn check_integer_return_bound_in_scope<'a>(
    calls: &'a FunctionCallSites,
    operator: &BinaryOperator,
    bound: &BigInt,
    entry_filter: Option<&[CheckerPredicate]>,
    proof: Option<&IntegerShowProof<'_>>,
) -> Option<Result<ProofCoverage<bool>, IntegerCheckFailure<'a>>> {
    let relation = IntegerRelation::from_operator(operator)?;
    let paths = match observe_integer_returns_in_scope(calls, entry_filter, None, false, ())? {
        Ok(ProofCoverage::Applicable(paths)) => paths,
        Ok(ProofCoverage::NoApplicableInputs) => return Some(Ok(ProofCoverage::NoApplicableInputs)),
        Err(failure) => return Some(Err(failure)),
    };
    if let Some(proof @ IntegerShowProof::Conditional { .. }) = proof {
        return Some(Ok(ProofCoverage::Applicable(
            evaluate_owning_show_conditional(paths, relation, bound, proof)?,
        )));
    }
    Some(Ok(ProofCoverage::Applicable(evaluate_borrowed_return_proof(&paths, relation, bound, proof)?)))
}

pub(super) fn evaluate_owning_show_conditional(
    paths: Vec<IntegerReturningPath<'_>>, relation: IntegerRelation, bound: &BigInt, proof: &IntegerShowProof<'_>,
) -> Option<bool> {
    for path in paths {
        if !path.output_satisfies(relation, bound)? || !path.shows(proof)? {
            return Some(false);
        }
    }
    Some(true)
}

#[cfg(feature = "internal-checker")]
pub(super) fn observe_authored_show_returns<'a>(
    calls: &'a FunctionCallSites, entry_filter: Option<&[CheckerPredicate]>,
    body: &'a super::ScalarBlock, value: &'a std::cell::OnceCell<Option<BigInt>>,
    branches: &'a [std::cell::OnceCell<Option<BigInt>>; 2],
) -> Option<Result<ProofCoverage<Vec<IntegerReturningPath<'a>>>, IntegerCheckFailure<'a>>> {
    observe_integer_returns_in_scope(calls, entry_filter, None, false, NamedAuthoredReturn { block: calls.structure.root, body, value, branches: Some(branches) })
}

#[cfg(feature = "internal-checker")]
pub(super) fn evaluate_mixed_entry_output(
    paths: &[IntegerReturningPath<'_>], formals: &[ReferenceBindingId],
    output: &IntegerShowConstraints<'_>, entry: &[Option<IntegerRelation>; 2],
) -> Option<bool> {
    let mut proved = true;
    let inactive = IntegerRelation::from_operator(&BinaryOperator::Equal)?;
    let mut typed_entry = [(0, inactive, false, CartesianRelation::Never); 2];
    let mut active = 0;
    for (axis, condition) in entry.iter().enumerate() {
        let Some(condition) = condition else { continue; };
        typed_entry[active] = (axis, condition.reversed(), condition.accepts(std::cmp::Ordering::Equal),
            CartesianRelation::prepare(*condition));
        active += 1;
    }
    let typed_entry = &typed_entry[..active];
    let uses_entry = !typed_entry.is_empty();
    for path in paths {
        let returned = match path.value {
            IntegerReturn::Alias(alias) => {
                if uses_entry && !formals.contains(alias) {
                    return None;
                }
                if !proved { continue; }
                Some(path.axes.iter().position(|known| *known == alias)?)
            }
            IntegerReturn::Const(value) => {
                if !proved { continue; }
                if !output.holds_value(value) {
                    proved = false;
                    continue;
                }
                if !uses_entry {
                    continue;
                }
                None
            }
        };
        if uses_entry && !path.axes.get(..formals.len())?.iter().copied().eq(formals.iter()) {
            return None;
        }
        for row in &path.state.0 {
            if returned.is_some_and(|axis| !output.holds_set(&row[axis])) {
                proved = false;
                break;
            }
            if !uses_entry {
                continue;
            }
            for &(axis, reversed, reflexive, comparison) in typed_entry {
                let old = row.get(axis)?;
                let holds = match (path.value, returned) {
                    (IntegerReturn::Const(value), _) => old.every_at_extremes(reversed, value),
                    (_, Some(returned)) if returned == axis => reflexive,
                    (_, Some(returned)) => comparison.holds(&row[returned], old)?,
                    _ => return None,
                };
                if !holds {
                    proved = false;
                    break;
                }
            }
            if !proved {
                break;
            }
        }
    }
    Some(proved)
}

pub(super) fn evaluate_borrowed_return_proof(
    paths: &[IntegerReturningPath<'_>], relation: IntegerRelation, bound: &BigInt, proof: Option<&IntegerShowProof<'_>>,
) -> Option<bool> {
    if let Some(IntegerShowProof::Sequence(claims)) = proof {
        let mut proved = true;
        for path in paths {
            if proved {
                proved = path.output_satisfies(relation, bound)?;
            }
            for claim in claims {
                if proved {
                    proved = shows_return_equality(&path.state, &path.axes, &path.value, claim)?;
                } else if matches!((&path.value, claim),
                    (IntegerReturn::Alias(actual), IntegerReturn::Alias(expected)) if actual != expected)
                {
                    return None;
                }
            }
        }
        return Some(proved);
    }
    #[cfg(feature = "internal-checker")]
    if let Some(IntegerShowProof::MixedSequence { formals, output, entry }) = proof {
        return evaluate_mixed_entry_output(paths, formals, output, entry);
    }
    #[cfg(feature = "internal-checker")]
    if let Some(IntegerShowProof::EntryComparison(entry)) = proof {
        return entry.holds(paths, Some((relation, bound)));
    }
    #[cfg(feature = "internal-checker")]
    if let Some(IntegerShowProof::GuardedOutput { guard, claims }) = proof {
        let guard_relation = IntegerRelation::from_operator(&guard.operator)?;
        let guard_cut = (guard_relation, &guard.bound);
        let else_cut = (guard_relation.complement(), &guard.bound);
        let mut literal_cuts = None;
        let mut proved = true;
        for path in paths {
            if matches!(path.value, IntegerReturn::Alias(alias) if *alias != guard.binding) {
                return None;
            }
            if !proved {
                continue;
            }
            let axis = path.axes.iter().position(|binding| **binding == guard.binding)?;
            let rows = &path.state.0;
            let arms_hold = |yes_ok, no_ok| match (yes_ok, no_ok) {
                (true, true) => true,
                (false, false) => false,
                _ => {
                    let allowed = if yes_ok { guard_cut.0 } else { else_cut.0 };
                    rows.iter().all(|row| row[axis].every_at_extremes(allowed, guard_cut.1))
                }
            };
            proved = match (path.value, claims) {
                (IntegerReturn::Alias(_), GuardedOutputClaims::Literal { yes, no }) =>
                    rows.iter().all(|row| row[axis].intervals().all(|(first, last)| {
                        relation.accepts_closed(first, last, bound) && {
                            let (yes_cut, no_cut) = literal_cuts.get_or_insert_with(||
                                forbidden_guarded_cuts(guard_cut, else_cut, (yes.0, &yes.1), (no.0, &no.1)));
                            !yes_cut.hits(first, last) && !no_cut.hits(first, last)
                        }
                    })),
                (IntegerReturn::Const(value), GuardedOutputClaims::Literal { yes, no }) =>
                    relation.accepts(value.cmp(bound))
                        && arms_hold(yes.0.accepts(value.cmp(&yes.1)), no.0.accepts(value.cmp(&no.1))),
                (IntegerReturn::Alias(_), GuardedOutputClaims::ImmutableEntry { yes, no }) => {
                    use std::cmp::Ordering::Equal;
                    let branch = match (yes.accepts(Equal), no.accepts(Equal)) {
                        (true, true) => None,
                        (true, false) => Some(guard_relation),
                        (false, true) => Some(else_cut.0),
                        (false, false) => {
                            proved = false;
                            continue;
                        }
                    };
                    let joint = (guard_cut.1 == bound).then(|| branch.map_or(relation, |arm| relation.intersection(arm)));
                    rows.iter().all(|row| row[axis].intervals().all(|(first, last)| {
                        if let Some(joint) = joint {
                            joint.accepts_closed(first, last, bound)
                        } else {
                            relation.accepts_closed(first, last, bound)
                                && branch.is_none_or(|allowed| allowed.accepts_closed(first, last, guard_cut.1))
                        }
                    }))
                }
                (IntegerReturn::Const(value), GuardedOutputClaims::ImmutableEntry { yes, no }) => {
                    if !relation.accepts(value.cmp(bound)) {
                        false
                    } else {
                        let (yes_cut, no_cut) = forbidden_guarded_cuts(guard_cut, else_cut, (yes.reversed(), value), (no.reversed(), value));
                        rows.iter().all(|row| row[axis].intervals().all(|(first, last)|
                            !yes_cut.hits(first, last) && !no_cut.hits(first, last)))
                    }
                }
            };
        }
        return Some(proved);
    }
    #[cfg(feature = "internal-checker")]
    if let Some(IntegerShowProof::Output(show)) = proof {
        let (relation, additional, skip_conjunct) = match show {
            IntegerShowOutput::Relation { relation: other, bound: other_bound } if other_bound == bound =>
                (relation.intersection(*other), None, None),
            IntegerShowOutput::Conjunction(atoms) => {
                let index = atoms.binary_search_by(|(_, literal)| literal.cmp(bound)).ok();
                let combined = index.map_or(relation, |index| relation.intersection(atoms[index].0));
                (combined, Some(show), index)
            }
            _ => (relation, Some(show), None),
        };
        let mut allowed = None;
        for path in paths {
            if !path.shows_output_with_bound(relation, bound, additional, skip_conjunct, &mut allowed)? {
                return Some(false);
            }
        }
        return Some(true);
    }
    for path in paths {
        if !path.output_satisfies(relation, bound)? {
            return Some(false);
        }
        match proof {
            None => {}
            Some(IntegerShowProof::Equality(claim)) => {
                if !shows_return_equality(&path.state, &path.axes, &path.value, claim)? {
                    return Some(false);
                }
            }
            _ => return None,
        }
    }
    Some(true)
}

fn integer_tail_type(calls: &FunctionCallSites) -> Option<&ScalarType> {
    let [result] = calls.boundary.results.as_slice() else {
        return None;
    };
    let [output] = calls.boundary.root_outputs.as_slice() else {
        return None;
    };
    (is_integer_type(&result.ty) && result.ty == output.ty).then_some(&result.ty)
}

fn ordinary_tail_type(calls: &FunctionCallSites, allow_bool: bool) -> Option<&ScalarType> {
    #[cfg(feature = "internal-checker")]
    if allow_bool {
        let results = &calls.boundary.results;
        if let ([result], [output]) = (results.as_slice(), calls.boundary.root_outputs.as_slice()) {
            if result.ty == ScalarType::Bool && output.ty == result.ty { return Some(&result.ty); }
        }
    }
    #[cfg(not(feature = "internal-checker"))]
    let _ = allow_bool;
    integer_tail_type(calls)
}


#[cfg(feature = "internal-checker")]
fn closed_literal_tail_type<'a>(calls: &'a FunctionCallSites, expected: &ScalarType) -> Option<&'a ScalarType> {
    if *expected == ScalarType::Char {
        let ([result], [output]) = (calls.boundary.results.as_slice(), calls.boundary.root_outputs.as_slice())
            else { return None; };
        return (result.ty == ScalarType::Char && output.ty == result.ty).then_some(&result.ty);
    }
    ordinary_tail_type(calls, *expected == ScalarType::Bool).filter(|tail| *tail == expected)
}

fn run_integer_callable<'a, const USE_IMPORTED_BOUND: bool, const COLLECT: bool, Authored: ScopedAuthoredReturn<'a>>(
    calls: &'a FunctionCallSites,
    tail: Option<&'a ScalarType>,
    entry_filter: Option<&[CheckerPredicate]>,
    returns: Option<&mut Vec<IntegerReturningPath<'a>>>,
    mut imports: &mut [Option<ImportedLocal<'a>>],
    exact_arguments: Option<&[&BigInt]>,
    mut handle_call: Option<&mut ActualCallHandler<'a, '_>>,
    mut failures: Option<&mut IntegerFailureCollection<'a, '_>>,
    proof_reflexive_branches: bool,
    authored_return: Authored,
) -> Option<Result<ProofCoverage<bool>, IntegerCheckFailure<'a>>> {
    let boundary = &calls.boundary;
    let checker_parameters = boundary.checker_parameter_bindings.as_deref()?;
    debug_assert_eq!(boundary.parameters.len(), checker_parameters.len());
    let mut roots = IntegerRoots {
        parameters: boundary.parameters.len(),
        proof_reflexive_branches,
        #[cfg(feature = "internal-checker")]
        allow_ordinary_integer_locals: Authored::ALLOW_ORDINARY_INTEGER_LOCALS
            || authored_return.discards_closed_float_output() || authored_return.mixed_guard_plan().is_some(),
        #[cfg(feature = "internal-checker")]
        allow_extended_scalar_locals: authored_return.allows_extended_scalar_locals()
            || authored_return.models_closed_radix(),
        #[cfg(feature = "internal-checker")]
        closed_float_guards: authored_return.discards_closed_float_output(),
        #[cfg(feature = "internal-checker")]
        closed_additive_guards: authored_return.models_additive_frames(),
        #[cfg(feature = "internal-checker")]
        imported_condition_arithmetic: authored_return.allows_imported_condition_arithmetic(),
        #[cfg(feature = "internal-checker")]
        mixed_guard_plan: authored_return.mixed_guard_plan(),
        #[cfg(feature = "internal-checker")]
        allow_symbolic_contextual_bool: COLLECT && !USE_IMPORTED_BOUND
            && authored_return.allows_extended_scalar_locals() && calls.structure.checker_has_bool_contextual_declaration,
        #[cfg(feature = "internal-checker")]
        allow_ordinary_affine_overwrites: Authored::ALLOW_ORDINARY_INTEGER_LOCALS || authored_return.allows_snapshot_history(),
        #[cfg(feature = "internal-checker")]
        allow_snapshot_history: authored_return.allows_snapshot_history(),
        #[cfg(feature = "internal-checker")]
        allow_ordinary_contextual_places: (Authored::ALLOW_ORDINARY_INTEGER_LOCALS || authored_return.allows_context_history())
            && calls.structure.has_ordinary_contextual_places(),
        #[cfg(feature = "internal-checker")]
        ordinary_comparison_work: ((Authored::ALLOW_ORDINARY_INTEGER_LOCALS
            || authored_return.discards_closed_float_output() || authored_return.mixed_guard_plan().is_some()
            || authored_return.allows_imported_condition_comparisons())
            && calls.structure.has_ordinary_predicates()).then_some(0),
        #[cfg(feature = "internal-checker")]
        symbolic_context_work: Authored::OBSERVE_FIXED_ARRAY.then_some(0),
        #[cfg(feature = "internal-checker")]
        callable_history: authored_return.callable_history(),
        #[cfg(feature = "internal-checker")]
        startup_trace: authored_return.startup_trace(),
        ..IntegerRoots::default()
    };
    for (binding, parameter) in checker_parameters.iter().zip(&boundary.parameters) {
        #[cfg(feature = "internal-checker")]
        if (roots.mixed_guard_plan.is_some() || roots.callable_history.is_some()) && matches!(parameter.ty, ScalarType::F32 | ScalarType::F64) {
            continue;
        }
        roots.add(binding, &parameter.ty);
    }
    roots.parameters = roots.axes.len();
    let projected = if COLLECT { failures.as_deref_mut()?.projected.take() } else { None };
    let projected_slot = projected.as_ref().map(|(slot, _)| *slot);
    #[cfg(feature = "internal-checker")]
    let fixed_array_entries = Authored::OBSERVE_FIXED_ARRAY.then(|| authored_return.take_fixed_array_entries()).flatten();
    #[cfg(not(feature = "internal-checker"))]
    let fixed_array_entries: Option<(usize, IntegerInputs)> = None;
    let entry = if let Some((arity, entries)) = fixed_array_entries {
        if entry_filter.is_some() || exact_arguments.is_some() || projected.is_some() || arity != roots.parameters {
            return None;
        }
        if entries.is_unreachable() { return Some(Ok(ProofCoverage::NoApplicableInputs)); }
        entries
    } else {
        let mut row: IntegerRow = if let Some((slot, row)) = projected {
            if row.len() != roots.parameters || (!row.cells.is_empty() && row.get(slot)?.is_empty()) {
                return None;
            }
            row
        } else if let Some(arguments) = exact_arguments {
            if arguments.len() != boundary.parameters.len() {
                return None;
            }
            exact_integer_entry_row(arguments)
        } else {
            #[cfg(feature = "internal-checker")]
            let allow_bool = Authored::ALLOW_ORDINARY_INTEGER_LOCALS
                || authored_return.allows_imported_boolean_entry()
                || (roots.callable_history.is_some() && calls.checker_has_authored_match_history());
            #[cfg(not(feature = "internal-checker"))]
            let allow_bool = false;
            roots.axes.iter()
                .map(|(_, ty)| {
                    #[cfg(feature = "internal-checker")]
                    if tail == Some(&ScalarType::Char) && **ty == ScalarType::Char {
                        return Some(Rc::new(IntegerSet::ordinary_character_domain()));
                    }
                    ordinary_parameter_set(ty, allow_bool).map(Rc::new)
                })
                .collect::<Option<IntegerRow>>()?
        };
        #[cfg(feature = "internal-checker")]
        if authored_return.models_additive_frames() {
            // A precondition can constrain the original typed arguments
            // even before the first additive local is defined.
            row.allow_wide_order = roots.parameters > 1;
            row.additive_parameter_count = roots.parameters;
        }
        for filter in entry_filter.into_iter().flatten() {
            match filter {
                CheckerPredicate::Boolean(true) => {}
                CheckerPredicate::Boolean(false) => return Some(Ok(ProofCoverage::NoApplicableInputs)),
                CheckerPredicate::NamedBoolEntry { .. } | CheckerPredicate::DirectiveDisjunction { .. }
                | CheckerPredicate::ProofReflexiveBranch(_) | CheckerPredicate::ProofEntryRelation { .. } => return None,
                CheckerPredicate::EntryDomain { binding, values } => {
                    let (axis, _) = roots.lookup(binding)?;
                    match row[axis].intersection(values) {
                        IntegerIntersection::Unchanged => {}
                        IntegerIntersection::Empty => return Some(Ok(ProofCoverage::NoApplicableInputs)),
                        IntegerIntersection::Changed(filtered) => row[axis] = Rc::new(filtered),
                    }
                }
                CheckerPredicate::Integer(predicate) => {
                    let (axis, ty) = roots.lookup(&predicate.binding)?;
                    if ty != &predicate.ty {
                        return None;
                    }
                    let kept = row[axis].keep(&predicate.operator, &predicate.bound)?;
                    if kept.is_empty() {
                        return Some(Ok(ProofCoverage::NoApplicableInputs));
                    }
                    row[axis] = Rc::new(kept);
                }
            }
        }
        IntegerInputs(vec![row])
    };
    #[cfg(feature = "internal-checker")]
    let entry = if COLLECT && !USE_IMPORTED_BOUND && authored_return.discards_closed_float_output()
        && entry_filter.is_none() && exact_arguments.is_none() && projected_slot.is_none()
        && returns.is_none() && roots.startup_trace.is_none()
    {
        closed_pair_requirement_domain(calls, &roots, &entry).unwrap_or(entry)
    } else { entry };
    #[cfg(feature = "internal-checker")]
    let entry = if authored_return.models_additive_frames()
        && super::checker_project::closed_ordinary_linear_writes(calls)
    {
        let mut entry=entry;
        roots.prepare_original_parameter_places(calls,&mut entry)?;
        entry
    } else {entry};
    let result = walk_integer_block::<USE_IMPORTED_BOUND, COLLECT, _>(calls, &mut roots, calls.structure.root, entry, tail, returns, &mut handle_call, &mut failures, &mut imports, authored_return)?;
    #[cfg(feature = "internal-checker")]
    if Authored::REQUIRE_TOTAL_RETURN && !matches!(result, IntegerControl::Returned) {
        return None;
    }
    if USE_IMPORTED_BOUND && !imports.is_empty() {
        #[cfg(feature = "internal-checker")]
        let skipped_shared = COLLECT
            && matches!(&result, IntegerControl::Continue(path) if path.is_unreachable())
            && imports.iter().all(|import| matches!(import, Some(ImportedLocal { values: ImportedIntegerValues::Shared { .. }, .. })));
        #[cfg(not(feature = "internal-checker"))]
        let skipped_shared = false;
        if !skipped_shared {
            return None;
        }
    }
    #[cfg(feature = "internal-checker")]
    let mut retained_unit_paths = false;
    #[cfg(not(feature = "internal-checker"))]
    let retained_unit_paths = false;
    #[cfg(feature = "internal-checker")]
    if let Some(tracker) = roots.callable_history {
        let mut tracker = tracker.borrow_mut();
        if !tracker.stopped {
            if let Some(arity) = tracker.unit_return_arity {
                retained_unit_paths = true;
                let IntegerControl::Continue(path) = &result else { return None; };
                tracker.charge(path.0.len())?;
                let mut pieces = Vec::with_capacity(path.0.len());
                for row in &path.0 {
                    let domains = row.cells.get(..arity)?;
                    let cost = domains.iter().try_fold(arity, |cost, domain| cost.checked_add(domain.interval_count()))?;
                    tracker.charge(cost)?;
                    let mut fuel=tracker.work.get();
                    let orders=row.formal_orders(arity,&mut fuel)?;
                    tracker.work.set(fuel);
                    pieces.push(UnitHistoryPiece { storage: row.storage.clone(), domains: domains.to_vec(), orders,
                        sum_facts: row.additive_sum_facts.clone(), steps: tracker.retained(row.callable_history)? });
                }
                tracker.unit_return_paths = Some(pieces);
            }
        }
    }
    if COLLECT {
        failures.as_deref_mut()?.continuation = match &result {
            IntegerControl::Continue(path) if path.is_unreachable() => IntegerRequirementContinuation::Empty,
            IntegerControl::Continue(_) if retained_unit_paths => IntegerRequirementContinuation::Feasible,
            IntegerControl::Continue(path) => match projected_slot {
                Some(slot) => IntegerRequirementContinuation::Projected(path.project_axis(slot)?),
                None => IntegerRequirementContinuation::Feasible,
            },
            IntegerControl::Returned if projected_slot.is_some() => return None,
            IntegerControl::Returned => IntegerRequirementContinuation::Feasible,
            IntegerControl::Fail(_) => IntegerRequirementContinuation::Empty,
            IntegerControl::PendingCall(_) => return None,
        };
    }
    match result {
        IntegerControl::Continue(_) | IntegerControl::Returned => {
            Some(Ok(ProofCoverage::Applicable(roots.reached_obligation)))
        }
        IntegerControl::Fail(failure) => Some(Err(failure)),
        IntegerControl::PendingCall(_) => None,
    }
}

#[cfg(all(test, feature = "internal-checker"))]
thread_local! {
    pub(super) static DIRECTIVE_DISJUNCTION_NORMALIZATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn directive_disjunction_cuts<'a>(
    [(lhs, left), (rhs, right)]: &'a [(IntegerRelation, BigInt); 2],
    (minimum, maximum): (&'a BigInt, &'a BigInt),
) -> Option<IntegerCutUnion<'a>> {
    let fits = |bound: &BigInt| minimum <= bound && bound <= maximum;
    if !fits(left) || !fits(right) {
        return None;
    }
    #[cfg(all(test, feature = "internal-checker"))]
    DIRECTIVE_DISJUNCTION_NORMALIZATIONS.with(|count| count.set(count.get() + 1));
    Some(IntegerCutUnion::new((*lhs, left), (*rhs, right), (minimum, maximum)))
}

#[cfg(feature = "internal-checker")]
enum OrdinaryComparisonCut<'a> {
    Constant(bool),
    Independent { axes: [usize; 2], relation: IntegerRelation },
    Bound { axis: usize, relation: IntegerRelation, bound: Cow<'a, BigInt> },
}

#[cfg(feature = "internal-checker")]
fn ordinary_comparison_cut(
    row: &IntegerRow, [left, right]: [usize; 2], relation: IntegerRelation,
) -> Option<OrdinaryComparisonCut<'_>> {
    use OrdinaryComparisonCut::{Bound, Constant};
    use std::cmp::Ordering::{Equal, Greater, Less};
    let left = row.canonical_axis(left);
    let right = row.canonical_axis(right);
    if left == right { return Some(Constant(relation.accepts(Equal))); }
    match (row[left].singleton_value(), row[right].singleton_value()) {
        (Some(l), Some(r)) => return Some(Constant(relation.accepts(l.cmp(r)))),
        (None, Some(r)) => return Some(Bound { axis: left, relation, bound: Cow::Borrowed(r) }),
        (Some(l), None) => return Some(Bound { axis: right, relation: relation.reversed(), bound: Cow::Borrowed(l) }),
        (None, None) => {}
    }

    let Some(class) = row.affine_class(left).filter(|class| class.contains(right)) else {
        return Some(OrdinaryComparisonCut::Independent { axes: [left, right], relation });
    };
    let zero = BigInt::default();
    let parts = |axis| {
        if axis == class.anchor { Some((false, &zero)) }
        else { let member = class.member(axis)?; Some((member.reflected, &member.offset)) }
    };
    let (left_reflected, left_offset) = parts(left)?;
    let (right_reflected, right_offset) = parts(right)?;
    if left_reflected == right_reflected {
        return Some(Constant(relation.accepts(left_offset.cmp(right_offset))));
    }
    // Put the positive slope on the left: 2*anchor R difference.
    let (relation, difference) = if left_reflected {
        (relation.reversed(), left_offset - right_offset)
    } else {
        (relation, right_offset - left_offset)
    };
    let mut bound = &difference / 2u8;
    let odd = (&difference % 2u8).bits() != 0;
    let relation = if odd {
        // Floor rather than truncate for a negative odd difference.
        if difference.sign() == num_bigint::Sign::Minus { bound -= 1u8; }
        match (relation.accepts(Less), relation.accepts(Greater)) {
            (same, other) if same == other => return Some(Constant(same)),
            (true, false) => IntegerRelation::from_operator(&BinaryOperator::LessEqual)?,
            (false, true) => IntegerRelation::from_operator(&BinaryOperator::Greater)?,
            _ => return None,
        }
    } else { relation };
    Some(Bound { axis: class.anchor, relation, bound: Cow::Owned(bound) })
}

#[cfg(feature = "internal-checker")]
const MAX_INDEPENDENT_COMPARISON_POINTS: usize = 16;

#[cfg(feature = "internal-checker")]
fn comparison_domain_size(values: &IntegerSet, max: usize, work: &mut usize) -> Option<Option<usize>> {
    let mut size = 0usize;
    for (first, last) in values.intervals() {
        charge_call_work(work, 1)?;
        let width = (last - first) + 1u8;
        if width > BigInt::from(max.checked_sub(size)?) { return Some(None); }
        size = size.checked_add(usize::try_from(width).ok()?)?;
    }
    Some(Some(size))
}

#[cfg(feature = "internal-checker")]
fn exact_comparison_cardinality(values: &IntegerSet, work: &mut usize) -> Option<BigInt> {
    let mut size = BigInt::default();
    for (first, last) in values.intervals() {
        charge_call_work(work, 1)?;
        size += (last - first) + 1u8;
    }
    Some(size)
}

// Existential projection of a comparison onto the coordinate we will
// enumerate. It discards only coordinates that have no matching value on
// the opposite axis; the actual accepted rows are still checked exactly.
#[cfg(feature = "internal-checker")]
fn comparison_candidate_points<'a>(
    points: &'a IntegerSet, other: &IntegerSet, relation: IntegerRelation,
    selected: [bool; 2], work: &mut usize,
) -> Option<Cow<'a, IntegerSet>> {
    use std::cmp::Ordering::{Equal, Greater, Less};
    let truth = match selected {
        [true, true] => return Some(Cow::Borrowed(points)),
        [false, false] => return Some(Cow::Owned(IntegerSet::default())),
        [_, yes] => yes,
    };
    charge_call_work(work, points.interval_count().saturating_add(other.interval_count()))?;
    let (low, high) = other.extremes()?;
    let keep = |operator, bound| -> Option<_> {
        Some(Cow::Owned(points.keep_relation(IntegerRelation::from_operator(&operator)?, bound)))
    };
    match (relation.accepts(Less) == truth, relation.accepts(Equal) == truth, relation.accepts(Greater) == truth) {
        (true, false, false) => keep(BinaryOperator::Greater, low),
        (true, true, false) => keep(BinaryOperator::GreaterEqual, low),
        (false, false, true) => keep(BinaryOperator::Less, high),
        (false, true, true) => keep(BinaryOperator::LessEqual, high),
        (false, true, false) => Some(match points.intersection(other) {
            IntegerIntersection::Unchanged => Cow::Borrowed(points),
            IntegerIntersection::Empty => Cow::Owned(IntegerSet::default()),
            IntegerIntersection::Changed(changed) => Cow::Owned(changed),
        }),
        (true, false, true) if low == high => keep(BinaryOperator::NotEqual, low),
        (true, false, true) | (true, true, true) => Some(Cow::Borrowed(points)),
        (false, false, false) => Some(Cow::Owned(IntegerSet::default())),
    }
}

#[cfg(feature = "internal-checker")]
fn independent_uniform(
    left: &IntegerSet, right: &IntegerSet, relation: IntegerRelation, work: &mut usize,
) -> Option<Option<bool>> {
    use std::cmp::Ordering::{Equal, Greater, Less};
    let (left_min, left_max) = left.extremes()?;
    let (right_min, right_max) = right.extremes()?;
    let less = left_min < right_max;
    let greater = left_max > right_min;
    let unequal = match (less, greater) {
        (true, true) if relation.accepts(Less) != relation.accepts(Greater) => return Some(None),
        (true, _) => relation.accepts(Less),
        (_, true) => relation.accepts(Greater),
        (false, false) => return Some(Some(relation.accepts(Equal))),
    };
    if unequal == relation.accepts(Equal) || left_max < right_min || right_max < left_min {
        return Some(Some(unequal));
    }

    // Equality can still be impossible inside overlapping extrema, for
    // instance when each input occupies different points of a hole.
    let mut lhs = left.intervals();
    let mut rhs = right.intervals();
    let (mut a, mut b) = (lhs.next(), rhs.next());
    while let (Some((af, al)), Some((bf, bl))) = (a, b) {
        charge_call_work(work, 1)?;
        if al < bf { a = lhs.next(); }
        else if bl < af { b = rhs.next(); }
        else { return Some(None); }
    }
    Some(Some(unequal))
}

#[cfg(feature = "internal-checker")]
fn prepared_comparison_axes(
    roots: &IntegerRoots<'_>, comparison: &super::reference::CheckerOrdinaryIntegerComparison,
) -> Option<[usize; 2]> {
    if comparison.contextual && !roots.allow_exact_contextual_resource_guard { return None; }
    let (left, left_ty) = roots.lookup(&comparison.operands[0])?;
    let (right, right_ty) = roots.lookup(&comparison.operands[1])?;
    (left_ty == &comparison.ty && right_ty == &comparison.ty).then_some([left, right])
}

#[cfg(feature = "internal-checker")]
enum OrdinaryIntegerAtom<'a> {
    Lexical([usize; 2], IntegerRelation),
    Literal(usize, IntegerRelation, &'a BigInt),
}

#[cfg(feature = "internal-checker")]
impl IntegerInputs {
    fn ordinary_comparison(
        &self, axes: [usize; 2], relation: IntegerRelation, selected: [bool; 2], work: &mut usize,
    ) -> Option<[Self; 2]> {
        self.ordinary_atom(OrdinaryIntegerAtom::Lexical(axes, relation), selected, work)
    }

    fn ordinary_atom(&self, atom: OrdinaryIntegerAtom<'_>, selected: [bool; 2], work: &mut usize) -> Option<[Self; 2]> {
        let mut output = [Self::default(), Self::default()];
        for row in &self.0 {
            Self::visit_ordinary_atom::<false>(row, &atom, selected, work, &mut |retained, lane, work| {
                if matches!(retained, Cow::Borrowed(_)) {
                    charge_call_work(work, retained.len().saturating_add(1))?;
                }
                output[lane].0.push(retained.into_owned());
                Some(false)
            })?;
        }
        Some(output)
    }

    // true from the visitor stops the search. A constant cut exposes its
    // original row without copying; materialized bounded cuts are shared with
    // ordinary branching (which continues until both requested lanes close).
    fn visit_ordinary_atom<const STOP_EARLY: bool>(
        row: &IntegerRow, atom: &OrdinaryIntegerAtom<'_>, selected: [bool; 2], work: &mut usize,
        accept: &mut impl FnMut(Cow<'_, IntegerRow>, usize, &mut usize) -> Option<bool>,
    ) -> Option<bool> {
        if row.has_additive_forms() {
            return additive_rows::visit_atom(row, atom, selected, work, accept);
        }
        let cut = match atom {
            OrdinaryIntegerAtom::Lexical(axes, relation) => {
                let lookups = usize::BITS - row.equal_axes().len().leading_zeros();
                charge_call_work(work, 8 + 2 * lookups as usize)?;
                ordinary_comparison_cut(row, *axes, *relation)?
            }
            OrdinaryIntegerAtom::Literal(axis, relation, bound) => {
                charge_call_work(work, 1)?;
                OrdinaryComparisonCut::Bound { axis: *axis, relation: *relation, bound: Cow::Borrowed(bound) }
            }
        };
        match cut {
            OrdinaryComparisonCut::Constant(result) =>
                if selected[result as usize] { accept(Cow::Borrowed(row), result as usize, work) } else { Some(false) },
            OrdinaryComparisonCut::Bound { axis, relation, bound } =>
                Self::visit_ordinary_bound(row, axis, relation, &bound, None, selected, work, accept),
            OrdinaryComparisonCut::Independent { axes, relation } => {
                if row.symbolic_order() || (row.allow_wide_order && !STOP_EARLY
                    && comparison_domain_size(&row[axes[0]],MAX_INDEPENDENT_COMPARISON_POINTS,work)?.is_none()
                    && comparison_domain_size(&row[axes[1]],MAX_INDEPENDENT_COMPARISON_POINTS,work)?.is_none())
                {
                    return relational_rows::visit_lexical_difference(row,axes,relation,selected,work,accept);
                }
                if let Some(uniform) = independent_uniform(&row[axes[0]], &row[axes[1]], relation, work)? {
                    if selected[uniform as usize] { accept(Cow::Borrowed(row), uniform as usize, work) } else { Some(false) }
                } else {
                    Self::visit_independent_comparison::<STOP_EARLY>(row, axes, relation, selected, work, accept)
                }
            }
        }
    }

    fn visit_independent_comparison<const STOP_EARLY: bool>(
        row: &IntegerRow, [left, right]: [usize; 2], relation: IntegerRelation, selected: [bool; 2], work: &mut usize,
        accept: &mut impl FnMut(Cow<'_, IntegerRow>, usize, &mut usize) -> Option<bool>,
    ) -> Option<bool> {
        let (small, broad, relation) = if STOP_EARLY {
            let left_size = exact_comparison_cardinality(&row[left], work)?;
            let right_size = exact_comparison_cardinality(&row[right], work)?;
            // Tie in favour of the source-left coordinate as before.
            if right_size < left_size { (right, left, relation) }
            else { (left, right, relation.reversed()) }
        } else {
            let left_size = comparison_domain_size(&row[left], MAX_INDEPENDENT_COMPARISON_POINTS, work)?;
            let right_limit = left_size.map_or(MAX_INDEPENDENT_COMPARISON_POINTS, |size| size.saturating_sub(1));
            let right_size = comparison_domain_size(&row[right], right_limit, work)?;
            let (small, broad, relation, count) = if let Some(size) = right_size {
                (right, left, relation, size)
            } else {
                (left, right, relation.reversed(), left_size?)
            };
            charge_call_work(work, count.saturating_add(row[small].interval_count()))?;
            (small, broad, relation)
        };
        let candidates = if STOP_EARLY {
            comparison_candidate_points(&row[small], &row[broad], relation, selected, work)?
        } else {
            Cow::Borrowed(row[small].as_ref())
        };
        for (first, last) in candidates.intervals() {
            if STOP_EARLY { charge_call_work(work, 1)?; }
            let mut point = first.clone();
            loop {
                if STOP_EARLY { charge_call_work(work, 1)?; }
                if Self::visit_ordinary_bound(row, broad, relation, &point, Some(small), selected, work, accept)? {
                    return Some(true);
                }
                if &point == last { break; }
                point += 1u8;
            }
        }
        Some(false)
    }

    fn visit_ordinary_bound(
        row: &IntegerRow, axis: usize, relation: IntegerRelation, bound: &BigInt, fixed: Option<usize>,
        selected: [bool; 2], work: &mut usize,
        accept: &mut impl FnMut(Cow<'_, IntegerRow>, usize, &mut usize) -> Option<bool>,
    ) -> Option<bool> {
        let intervals = row[axis].interval_count();
        charge_call_work(work, intervals.saturating_mul(3).saturating_add(5))?;
        let subsets = match selected {
            [true, true] => {
                let (yes, no) = row[axis].split_relation(relation, bound);
                [Some(no), Some(yes)]
            }
            [true, false] => [Some(row[axis].keep_relation(relation.complement(), bound)), None],
            [false, true] => [None, Some(row[axis].keep_relation(relation, bound))],
            [false, false] => [None, None],
        };
        for (lane, narrowed) in subsets.into_iter().enumerate() {
            let Some(narrowed) = narrowed else { continue; };
            if narrowed.is_empty() { continue; }
            charge_call_work(work, row.len().saturating_add(1))?;
            let changed = narrowed != *row[axis];
            if changed {
                charge_call_work(work, row.equal_axes().len())?;
                row.charge_affine_replacement(axis, narrowed.interval_count(), work)?;
            }
            if let Some(fixed) = fixed {
                charge_call_work(work, row.equal_axes().len().saturating_add(1))?;
                row.charge_affine_replacement(fixed, 1, work)?;
            }
            let mut retained = row.clone();
            if changed { retained.replace_domain(axis, Rc::new(narrowed)); }
            if let Some(fixed) = fixed {
                // The selected singleton belongs to the incoming typed cell;
                // the two axes have already been proven independent in this row.
                retained.replace_domain(fixed, Rc::new(IntegerSet::singleton(bound)));
            }
            if retained.symbolic_order() {
                for row in retained.normalize_orders(&[],work)?.0 {
                    if accept(Cow::Owned(row),lane,work)? {return Some(true);}
                }
            } else if accept(Cow::Owned(retained), lane, work)? { return Some(true); }
        }
        Some(false)
    }

    fn prepared_difference_comparison(
        &self, comparison: &super::reference::CheckerPreparedDifferenceComparison,
        roots: &IntegerRoots<'_>, selected: [bool; 2], work: &mut usize,
    ) -> Option<[Self; 2]> {
        use super::reference::CheckerPreparedIntegerOperand;
        let additive = self.0.iter().any(IntegerRow::has_additive_forms);
        if !(roots.closed_float_guards || roots.imported_condition_arithmetic || roots.closed_additive_guards) { return None; }
        let left = roots.lookup(&comparison.lhs)?;
        if left.1 != &comparison.ty { return None; }
        let depth = roots.axes.len();
        if self.0.iter().any(|row| row.len() != depth) { return None; }
        fn operand<'a>(
            term: &'a CheckerPreparedIntegerOperand, roots: &IntegerRoots<'_>, expected: &ScalarType,
        ) -> Option<IntegerCalculationOperand<'a>> {
            match term {
                CheckerPreparedIntegerOperand::Literal(value) => Some((Some(value), None)),
                CheckerPreparedIntegerOperand::Binding(binding) => {
                    let (axis, ty) = roots.lookup(binding)?;
                    (ty == expected).then_some((None, Some(axis)))
                }
            }
        }
        let lhs = operand(&comparison.rhs[0], roots, &comparison.ty)?;
        let rhs = operand(&comparison.rhs[1], roots, &comparison.ty)?;
        charge_partition_capture(work, self, depth)?;
        let mut computed = Self(self.0.clone());
        let mut local = Some(*work);
        let mut affine = None;
        if additive || roots.closed_additive_guards {
            for row in &mut computed.0 {
                row.append_additive(AuthoredIntegerOperation::Subtract, lhs, rhs, &comparison.ty,
                    local.get_or_insert(0))?;
            }
        } else {
            computed.append_ordinary_calculation(
                AuthoredIntegerOperation::Subtract, lhs, rhs, &comparison.ty, &mut local, &mut affine,
            )?;
        }
        *work = local?;
        charge_call_work(work, affine.unwrap_or(0))?;
        let mut lanes = computed.ordinary_comparison([left.0, depth], comparison.relation, selected, work)?;
        for lane in &mut lanes {
            charge_partition_capture(work, lane, depth.checked_add(1)?)?;
            lane.drop_locals(depth);
        }
        Some(lanes)
    }

    fn ordinary_boolean<'s, 'h>(
        &'s self, condition: &'s super::reference::CheckerOrdinaryBoolean, roots: &IntegerRoots<'_>,
        selected: [bool; 2], work: &mut usize,
        history: Option<(&'s FunctionCallSites, OccurrenceOrdinal, &'s std::cell::RefCell<CallableHistories<'h>>)>,
    ) -> Option<[Self; 2]> {
        let topology = history.map(|(calls, condition, _)| (calls, condition));
        self.ordinary_boolean_recorded(condition, roots, selected, work, topology,
            |span, lanes, work| {
                let (_, _, tracker) = history?;
                let mut tracker = tracker.borrow_mut();
                for (lane, rows) in lanes.iter_mut().enumerate() {
                    charge_call_work(work, rows.0.len())?;
                    let decision = lane != 0;
                    let step = tracker.step_owner.map_or(CallableHistoryStep::Branch(span, decision),
                        |owner| CallableHistoryStep::ProviderBranch(owner, span, decision));
                    for row in &mut rows.0 { tracker.append(row, step); }
                }
                Some(())
            })
    }

    fn ordinary_boolean_recorded<'s>(
        &'s self, condition: &'s super::reference::CheckerOrdinaryBoolean, roots: &IntegerRoots<'_>,
        selected: [bool; 2], work: &mut usize, topology: Option<(&'s FunctionCallSites, OccurrenceOrdinal)>,
        mut record: impl FnMut(super::ByteSpan, &mut [Self; 2], &mut usize) -> Option<()>,
    ) -> Option<[Self; 2]> {
        use super::reference::CheckerOrdinaryBoolean as Boolean;
        type Topology<'s> = (&'s FunctionCallSites, OccurrenceOrdinal);
        enum Input<'s> { Borrowed(&'s IntegerInputs), Owned(IntegerInputs) }
        impl std::ops::Deref for Input<'_> {
            type Target = IntegerInputs;
            fn deref(&self) -> &Self::Target {
                match self { Self::Borrowed(input) => input, Self::Owned(input) => input }
            }
        }
        enum Frame<'s> {
            Visit(Input<'s>, &'s Boolean, [bool; 2], Option<Topology<'s>>),
            Not,
            Left(&'s Boolean, usize, [bool; 2], Option<Topology<'s>>),
            Right(IntegerInputs, usize),
        }
        fn child<'s>(history: Option<Topology<'s>>, edge: OccurrenceEdge)
            -> Option<Option<Topology<'s>>> {
            let Some((calls, ordinal)) = history else { return Some(None); };
            let OccurrenceNode::Expression(child) = calls.structure.edges.get(&(OccurrenceParent::Expression(ordinal), edge))?
                else { return None; };
            Some(Some((calls, *child)))
        }
        let mut pending = vec![Frame::Visit(Input::Borrowed(self), condition, selected, topology)];
        let mut result = None;
        while let Some(frame) = pending.pop() {
            match frame {
                Frame::Not => {
                    let [no, yes] = result.take()?;
                    result = Some([yes, no]);
                }
                Frame::Left(right, continuing, selected, history) => {
                    let mut lanes: [Self; 2] = result.take()?;
                    let input = std::mem::take(&mut lanes[continuing]);
                    pending.push(Frame::Right(std::mem::take(&mut lanes[1 - continuing]), 1 - continuing));
                    pending.push(Frame::Visit(Input::Owned(input), right, selected, child(history, OccurrenceEdge::BinaryRight)?));
                }
                Frame::Right(mut stopped, lane) => {
                    let mut branch: [Self; 2] = result.take()?;
                    let incoming = branch[lane].0.len();
                    if incoming != 0 {
                        let total = stopped.0.len().checked_add(incoming)?;
                        let relocated = if total > stopped.0.capacity() { stopped.0.len() } else { 0 };
                        charge_call_work(work, incoming.saturating_add(relocated))?;
                        stopped.0.append(&mut branch[lane].0);
                    }
                    branch[lane] = stopped;
                    result = Some(branch);
                }
                Frame::Visit(input, condition, selected, history) => {
                    if history.is_some_and(|(calls, site)|
                        calls.structure.checked_types.expressions.get(&site) != Some(&ScalarType::Bool))
                    { return None; }
                    if input.is_unreachable() {
                        result = Some([Self::default(), Self::default()]);
                        continue;
                    }
                    charge_call_work(work, 1)?;
                    let mut lanes = match condition {
                        Boolean::Not(value) => {
                            pending.push(Frame::Not);
                            pending.push(Frame::Visit(input, value, [selected[1], selected[0]],
                                child(history, OccurrenceEdge::UnaryOperand)?));
                            continue;
                        }
                        Boolean::And(operands) | Boolean::Or(operands) => {
                            let continuing = usize::from(matches!(condition, Boolean::And(_)));
                            let mut left_selected = selected;
                            left_selected[continuing] = true;
                            pending.push(Frame::Left(&operands[1], continuing, selected, history));
                            pending.push(Frame::Visit(input, &operands[0], left_selected, child(history, OccurrenceEdge::BinaryLeft)?));
                            continue;
                        }
                        Boolean::Constant(value) => {
                            let lane = *value as usize;
                            let mut lanes = [Self::default(), Self::default()];
                            if selected[lane] {
                                lanes[lane] = match input {
                                    Input::Borrowed(rows) => {
                                        for row in &rows.0 {
                                            charge_call_work(work, row.len().saturating_add(1))?;
                                        }
                                        Self(rows.0.clone())
                                    }
                                    Input::Owned(rows) => rows,
                                };
                            }
                            lanes
                        }
                        Boolean::Opaque | Boolean::Call(_) | Boolean::PureFloatThreshold { .. } => return None,
                        Boolean::Binding(binding) | Boolean::ContextualBinding(binding) => {
                            if matches!(condition, Boolean::ContextualBinding(_))
                                && !roots.allow_exact_contextual_bool && !roots.allow_symbolic_contextual_bool
                            {
                                return None;
                            }
                            let (axis, ty) = roots.lookup(binding)?;
                            if *ty != ScalarType::Bool { return None; }
                            let one = BigInt::from(1u8);
                            let relation = IntegerRelation::from_operator(&BinaryOperator::Equal)?;
                            input.ordinary_atom(OrdinaryIntegerAtom::Literal(axis, relation, &one), selected, work)?
                        }
                        Boolean::Integer(predicate) => {
                            let (axis, ty) = roots.lookup(&predicate.binding)?;
                            if ty != &predicate.ty { return None; }
                            let relation = IntegerRelation::from_operator(&predicate.operator)?;
                            input.ordinary_atom(OrdinaryIntegerAtom::Literal(axis, relation, &predicate.bound), selected, work)?
                        }
                        Boolean::Lexical(comparison) => {
                            let axes = prepared_comparison_axes(roots, comparison)?;
                            input.ordinary_comparison(axes, comparison.relation, selected, work)?
                        }
                        Boolean::Difference(comparison) =>
                            input.prepared_difference_comparison(comparison, roots, selected, work)?,
                    };
                    // Only evaluated atoms belong to the path; unvisited
                    // right operands never contribute branch events.
                    if let Some((calls, ordinal)) = history {
                        record(calls.occurrences.get(ordinal.0)?.span, &mut lanes, work)?;
                    }
                    result = Some(lanes);
                }
            }
        }
        result
    }

    fn exact_startup_compound_branch(
        &self, calls: &FunctionCallSites, condition: OccurrenceOrdinal, roots: &mut IntegerRoots<'_>,
    ) -> Option<Option<[Self; 2]>> {
        let Some((source, trace)) = roots.startup_trace.as_ref().filter(|(_, trace)|
            trace.borrow().admits_typed_ordinary_startup()) else { return Some(None); };
        let Some(tree) = calls.structure.checker_ordinary_booleans.get(&condition)
            .filter(|tree| call_free_history_boolean(tree)) else { return Some(None); };
        let [row] = self.0.as_slice() else { return None; };
        if row.iter().any(|domain| domain.singleton_value().is_none()) { return None; }
        let mut work = roots.ordinary_comparison_work?;
        charge_call_work(&mut work,row.len())?;
        let mut events = Vec::new();
        let rows = self.ordinary_boolean_recorded(tree,roots,[true,true],&mut work,Some((calls,condition)),
            |span, lanes, work| {
                let taken = match (lanes[0].0.as_slice(),lanes[1].0.as_slice()) {
                    ([_],[]) => false, ([],[_]) => true, _ => return None,
                };
                charge_call_work(work,1)?;
                events.push((span,taken));
                Some(())
            })?;
        if rows[0].is_unreachable() == rows[1].is_unreachable() { return None; }
        for (span,taken) in events {
            trace.try_borrow_mut().ok()?.branch(wosy_syntax::SourceSpan::new((*source).clone(),span),taken)?;
        }
        roots.ordinary_comparison_work = Some(work);
        Some(Some(rows))
    }

    fn callable_compound_branch(
        &self, calls: &FunctionCallSites, condition: OccurrenceOrdinal, roots: &IntegerRoots<'_>, selected: [bool; 2],
    ) -> Option<Option<[Self; 2]>> {
        let Some(tracker) = roots.callable_history else { return Some(None); };
        let Some(tree) = calls.structure.checker_ordinary_booleans.get(&condition) else { return Some(None); };
        if !call_free_history_boolean_with_difference(tree, roots.closed_float_guards || roots.closed_additive_guards) { return Some(None); }
        let mut work = tracker.borrow().work.get();
        let rows = self.ordinary_boolean(tree, roots, selected, &mut work, Some((calls, condition, tracker)))?;
        tracker.borrow().work.set(work);
        Some(Some(rows))
    }

    fn observed_boolean_guard(&self, calls: &FunctionCallSites, condition: OccurrenceOrdinal,
        roots: &IntegerRoots<'_>) -> Option<Option<[Self; 2]>> {
        if roots.callable_history.is_none() { return Some(None); }
        let Some(guard) = observed_boolean_inputs(calls, condition) else { return Some(None); };
        let getter = guard.calls.iter().any(|&site| observed_getter_signature(calls, site).is_some());
        let pure = guard.calls.iter().any(|&site| calls.structure.checked_types.expressions.get(&site)
            .is_some_and(|ty| observed_float_argument_sites(calls,site,ty).is_some()));
        if (guard.integer && roots.observed_float_field_read.is_none())
            || (getter && roots.observed_scalar_getter.is_none())
            || (pure && roots.observed_float_call.is_none()) { return Some(None); }
        // A source-backed predicate must either consume its current cells or
        // decline. Pure predicates keep the existing symbolic route.
        if guard.reads.is_empty() && !getter && !pure
            && (!guard.integer || !observed_locals_are_singletons(roots, self, &guard.locals)) {
            return Some(None);
        }
        let mut rows = [Self::default(), Self::default()];
        for mut row in self.0.iter().cloned() {
            let selected = evaluate_observed_boolean(calls, condition, roots, &mut row)?;
            rows[usize::from(selected)].0.push(row);
        }
        Some(Some(rows))
    }

    fn observed_float_guard(&self, calls: &FunctionCallSites, site: OccurrenceOrdinal, roots: &IntegerRoots<'_>) -> Option<Option<[Self; 2]>> {
        if roots.observed_float_field_read.is_none() { return Some(None); }
        let Some((left, op, right)) = calls.structure.projected_f32_comparisons.get(&site) else { return Some(None); };
        let relation = IntegerRelation::from_operator(op)?;
        let mut rows = [Self::default(), Self::default()];
        for row in &self.0 {
            let left = exact_observed_float_operand(calls, *left, row)?;
            let right = exact_observed_float_operand(calls, *right, row)?;
            let accepted = relation.accepts(f32::from_bits(left.0).partial_cmp(&f32::from_bits(right.0))?);
            rows[usize::from(accepted)].0.push(row.clone());
        }
        Some(Some(rows))
    }

    fn ordinary_predicate_at(
        &self, structure: &OccurrenceStructure, condition: OccurrenceOrdinal, roots: &mut IntegerRoots<'_>,
        selected: [bool; 2],
    ) -> Option<Option<[Self; 2]>> {
        if roots.named_exact_bool {
            use super::reference::CheckerOrdinaryBoolean as Boolean;
            let (binding, negated) = match structure.checker_ordinary_booleans.get(&condition) {
                Some(Boolean::Binding(binding)) => (binding, false),
                Some(Boolean::Not(operand)) => match operand.as_ref() {
                    Boolean::Binding(binding) => (binding, true),
                    _ => return Some(None),
                },
                _ => return Some(None),
            };
            let (axis, ty) = roots.lookup(binding)?;
            if *ty != ScalarType::Bool || axis >= roots.parameters { return None; }
            let relation = IntegerRelation::from_operator(if negated { &BinaryOperator::NotEqual } else { &BinaryOperator::Equal })?;
            let work = roots.ordinary_comparison_work.get_or_insert(0);
            return self.ordinary_atom(OrdinaryIntegerAtom::Literal(axis, relation, &BigInt::from(1u8)), selected, work).map(Some);
        }
        let Some(mut work) = roots.ordinary_comparison_work else { return Some(None); };
        let partitions = if let Some(compound) = structure.checker_ordinary_booleans.get(&condition) {
            self.ordinary_boolean(compound, roots, selected, &mut work, None)?
        } else if let Some(comparison) = structure.checker_ordinary_integer_comparisons.get(&condition) {
            let axes = prepared_comparison_axes(roots, comparison)?;
            self.ordinary_comparison(axes, comparison.relation, selected, &mut work)?
        } else {
            return Some(None);
        };
        roots.ordinary_comparison_work = Some(work);
        Some(Some(partitions))
    }

}

#[cfg(feature = "internal-checker")]
struct ExactLexicalAssignment {
    members: Vec<(usize, OccurrenceOrdinal)>,
    evaluated: Vec<(usize, Rc<IntegerSet>)>,
    width: usize,
}

#[cfg(feature = "internal-checker")]
enum ExactAssignmentProgress<'a> {
    Done,
    ValueArm(BlockOrdinal),
    Call { occurrence: OccurrenceOrdinal, ty: &'a ScalarType },
}

#[cfg(feature = "internal-checker")]
struct ExactAssignmentCall {
    assignment: ExactLexicalAssignment,
    occurrence: OccurrenceOrdinal,
    ready: bool,
}

#[cfg(feature = "internal-checker")]
enum PendingAssignmentCall {
    Exact(ExactAssignmentCall),
    Parallel(ParallelAssignmentCall),
}

/// The destination is not bound by the nested call. Its returned value is
/// retained with the other sampled RHS operands until this group commits.
#[cfg(feature = "internal-checker")]
struct ParallelAssignmentCall {
    changes: Vec<Option<ParallelScalarSource>>,
    calls: Vec<(OccurrenceOrdinal, usize)>,
    next: usize,
    temporary: usize,
}

#[cfg(feature = "internal-checker")]
struct ExactValueAssignment {
    pending: ExactLexicalAssignment,
    arm: BlockOrdinal,
    scope_depth: usize,
}

struct IntegerBranchFrame {
    #[cfg(feature = "internal-checker")]
    value_assignment: Option<ExactValueAssignment>,
    block: BlockOrdinal,
    next: usize,
    depth: usize,
    axis: Option<usize>,
    keep_arm_rows: bool,
    alternate: Option<(Option<BlockOrdinal>, IntegerInputs)>,
    first: Option<IntegerInputs>,
}

#[cfg(feature = "internal-checker")]
enum GuardFrame {
    Negate,
    EvaluateRight { continuing: usize, right: super::reference::CheckerOrdinaryBoolean },
    Merge { stop: usize, short: IntegerInputs },
}

#[cfg(feature = "internal-checker")]
enum GuardProgress {
    Call(OccurrenceOrdinal),
    Done([IntegerInputs; 2]),
}

#[cfg(feature = "internal-checker")]
fn group_callable_rows<T>(
    rows: impl IntoIterator<Item = T>, history: impl Fn(&T) -> usize,
    count: usize, tracker: &std::cell::RefCell<CallableHistories<'_>>,
) -> Option<Vec<Vec<T>>> {
    tracker.borrow().charge(count.saturating_mul(2))?;
    let mut order = HashMap::new();
    let mut groups = Vec::<Vec<T>>::new();
    for row in rows {
        let group = *order.entry(history(&row)).or_insert_with(|| {
            let index = groups.len();
            groups.push(Vec::new());
            index
        });
        groups[group].push(row);
    }
    Some(groups)
}

// Use the same typed numeric partition as the ordinary Boolean walker,
// but keep the two authored operand decisions lost by its compact union.
#[cfg(feature = "internal-checker")]
fn partition_snapshot_disjunction(
    roots: &IntegerRoots<'_>, before: &IntegerInputs, predicate: &CheckerPredicate, work: &mut usize,
    mut event: impl FnMut(&mut IntegerInputs, super::ByteSpan, bool, &mut usize) -> Option<()>,
) -> Option<[IntegerInputs; 2]> {
    let CheckerPredicate::DirectiveDisjunction {
        binding, ty, atoms: [(left, first), (right, second)], operands: [lhs, rhs],
    } = predicate else { return None; };
    let (axis, checked) = roots.lookup(binding)?;
    if ty != checked { return None; }
    let [mut remainder, mut first_pass] = before.ordinary_atom(
        OrdinaryIntegerAtom::Literal(axis, *left, first), [true, true], work)?;
    event(&mut first_pass, *lhs, true, work)?;
    event(&mut remainder, *lhs, false, work)?;
    let [mut rejecting, mut second_pass] = remainder.ordinary_atom(
        OrdinaryIntegerAtom::Literal(axis, *right, second), [true, true], work)?;
    event(&mut second_pass, *rhs, true, work)?;
    event(&mut rejecting, *rhs, false, work)?;
    charge_call_work(work, first_pass.0.len().saturating_add(second_pass.0.len()))?;
    first_pass.0.append(&mut second_pass.0);
    Some([rejecting, first_pass])
}

#[cfg(feature = "internal-checker")]
pub(super) fn single_lexical_requirement(
    mut input: &super::reference::CheckerOrdinaryBoolean,
) -> Option<(&super::reference::CheckerOrdinaryIntegerComparison, IntegerRelation)> {
    use super::reference::CheckerOrdinaryBoolean as B;
    let mut negated = false;
    while let B::Not(inner) = input {
        negated = !negated;
        input = inner;
    }
    let B::Lexical(comparison) = input else { return None; };
    let relation = if negated { comparison.relation.complement() } else { comparison.relation };
    Some((comparison, relation))
}

#[cfg(feature = "internal-checker")]
fn compound_lexical_operands(
    tree: &super::reference::CheckerOrdinaryBoolean, roots: &IntegerRoots<'_>,
) -> Option<Vec<[usize; 2]>> {
    use super::reference::CheckerOrdinaryBoolean as B;
    let mut pending = vec![tree];
    let mut operands = Vec::new();
    while let Some(node) = pending.pop() {
        match node {
            B::And(children) | B::Or(children) => pending.extend(children.iter()),
            B::Not(inner) => pending.push(inner),
            B::Constant(_) => {}
            B::Lexical(comparison) => operands.push(prepared_comparison_axes(roots, comparison)?),
            _ => return None,
        }
    }
    (operands.len() > 1).then_some(operands)
}

// Every predicate in this fragment depends only on the orders of the same
// three authenticated coordinates. The ordinary evaluator still records
// each original short-circuit occurrence on the selected real triples.
#[cfg(feature = "internal-checker")]
fn radix_lexical_representatives(
    before: &IntegerInputs, operands: &[[usize; 2]], work: &mut usize,
) -> Option<IntegerInputs> {
    let mut scoped=Vec::new();
    for row in &before.0 {
        let Some(factors)=&row.closed_radix else {
            charge_call_work(work,row.len())?;
            scoped.push(row.clone());
            continue;
        };
        if !operands.iter().all(|axes|radix_order_endpoints(row,*axes).is_some()) {return None;}
        let mut base=row.clone();
        base.closed_radix=None;
        let mut active=vec![base];
        for (index,relation) in factors.iter().enumerate() {
            let original=relation.endpoints();
            let read=|axis:Option<usize>|match axis {
                Some(axis)=>row.get(axis).map(Rc::as_ref),
                None=>Some(relation.domain.as_ref()),
            };
            let values=[read(original[0])?,read(original[1])?,read(original[2])?];
            let relevant=operands.iter().any(|axes|radix_order_endpoints(row,*axes)
                .is_some_and(|(dependency,_)|dependency==index));
            let representatives=if relevant {
                super::symbolic_integer::signed_radix_order_representatives(
                    values[0],values[1],values[2],&relation.radix,work)?
            } else {
                super::symbolic_integer::signed_radix_projection(
                    values[0],values[1],values[2],&relation.radix,work)?
                    .map(|region|region.first).into_iter().collect()
            };
            let mut next=Vec::new();
            for previous in active {
                for point in &representatives {
                    charge_call_work(work,previous.len())?;
                    let mut witness=previous.clone();
                    for (axis,value) in original.into_iter().zip(point) {
                        if let Some(axis)=axis {
                            witness.charge_affine_replacement(axis,1,work)?;
                            witness.replace_domain(axis,Rc::new(IntegerSet::singleton(value)));
                        }
                    }
                    next.push(witness);
                }
            }
            active=next;
        }
        scoped.extend(active);
    }
    Some(IntegerInputs(scoped))
}

#[cfg(feature = "internal-checker")]
fn compound_terminal_pair<'a>(
    trees: impl IntoIterator<Item = &'a super::reference::CheckerOrdinaryBoolean>, roots: &IntegerRoots<'_>,
) -> Option<([usize; 2], Vec<OrdinaryIntegerAtom<'a>>)> {
    use super::reference::CheckerOrdinaryBoolean as B;
    let mut pending: Vec<_> = trees.into_iter().collect();
    let mut lexical = Vec::new();
    let mut literals = Vec::new();
    while let Some(node) = pending.pop() {
        match node {
            B::And(children) | B::Or(children) => pending.extend(children.iter()),
            B::Not(inner) => pending.push(inner),
            B::Constant(_) => {}
            B::Lexical(comparison) => lexical.push(prepared_comparison_axes(roots, comparison)?),
            B::Integer(predicate) => {
                let (axis, ty) = roots.lookup(&predicate.binding)?;
                if ty != &predicate.ty { return None; }
                let relation = IntegerRelation::from_operator(&predicate.operator)?;
                literals.push((axis, relation, &predicate.bound));
            }
            _ => return None,
        }
    }
    let pair = same_terminal_lexical_pair(&lexical)?;
    if !literals.iter().all(|(axis, _, _)| pair.contains(axis)) { return None; }
    Some((pair, literals.into_iter().map(|(axis, relation, bound)|
        OrdinaryIntegerAtom::Literal(axis, relation, bound)).collect()))
}

// On Require only, a pure tree over one unchanged lexical pair has
// exactly three categories. The ordinary ordered checker can use one real
// representative per category and preserve each original short circuit.
// No branch continuation or subsequent output state receives that sample.
#[cfg(feature = "internal-checker")]
fn terminal_pair_order_representatives(
    before: &IntegerInputs, [left, right]: [usize; 2], work: &mut usize,
) -> Option<IntegerInputs> {
    let mut representatives = Vec::new();
    for row in &before.0 {
        for operator in [BinaryOperator::Less, BinaryOperator::Equal, BinaryOperator::Greater] {
            let relation = IntegerRelation::from_operator(&operator)?;
            IntegerInputs::visit_ordinary_atom::<true>(
                row, &OrdinaryIntegerAtom::Lexical([left, right], relation),
                [false, true], work, &mut |value, _, work| {
                    if matches!(value, Cow::Borrowed(_)) {
                        charge_call_work(work, value.len().saturating_add(1))?;
                    }
                    representatives.push(value.into_owned());
                    Some(true)
                },
            )?;
        }
    }
    Some(IntegerInputs(representatives))
}

#[cfg(feature = "internal-checker")]
fn terminal_pair_partition(
    before: &IntegerInputs, axes: [usize; 2], literals: Vec<OrdinaryIntegerAtom<'_>>, work: &mut usize,
) -> Option<IntegerInputs> {
    let mut cells = None::<IntegerInputs>;
    for atom in literals {
        // Literal boundaries stay exact before a representative from each
        // order in each fixed-truth cell is passed to the ordinary checker.
        let [mut lower, upper] = cells.as_ref().unwrap_or(before).ordinary_atom(atom, [true, true], work)?;
        lower.0.extend(upper.0);
        cells = Some(lower);
    }
    terminal_pair_order_representatives(cells.as_ref().unwrap_or(before), axes, work)
}

#[cfg(feature = "internal-checker")]
fn closed_pair_requirement_domain(
    calls: &FunctionCallSites, roots: &IntegerRoots<'_>, entry: &IntegerInputs,
) -> Option<IntegerInputs> {
    use super::reference::CheckerOrdinaryBoolean as B;
    let structure = &calls.structure;
    if !calls.call_occurrences.is_empty() || !structure.module_storage_uses.is_empty()
        || !calls.callable_escapes.is_empty() || !calls.arms.is_empty()
        || calls.conditionals.is_empty() || structure.checker_directives.is_empty()
    { return None; }
    let mut criteria = Vec::<Cow<'_,B>>::new();
    let mut has_branch = false;
    for block in &structure.blocks {
        if block.unsafe_context { return None; }
        for item in &block.items {
            let (site, predicate) = match item.kind {
                BlockItemKind::Evaluation { expression } => {
                    if let Some(directive) = structure.checker_directives.get(&expression) {
                        if directive.operation != CheckerOperation::Require || directive.output.has_module_values
                            || !directive.output.state_files.is_empty() || directive.output.code_value.literal().is_none()
                        { return None; }
                        (expression, directive.predicate.as_ref())
                    } else {
                        let condition = match calls.conditionals.get(&expression)? {
                            ConditionalRegion::Unit { condition, .. } => *condition,
                            ConditionalRegion::Value { condition, .. }
                                if structure.checked_types.expressions.get(&expression) == Some(&ScalarType::Unit) => *condition,
                            _ => return None,
                        };
                        has_branch = true;
                        (condition, structure.checker_branches.get(&condition))
                    }
                }
                BlockItemKind::FinalOutput(slot) => {
                    if slot.output != 0 || !matches!(structure.checked_types.expressions.get(&slot.expression),
                        Some(ScalarType::F32 | ScalarType::F64))
                    { return None; }
                    if structure.checker_literal_float_outputs.contains(&slot.expression) { continue; }
                    let ConditionalRegion::Value { condition, resume, .. } =
                        calls.conditionals.get(&slot.expression)? else { return None; };
                    if *resume != slot.expression { return None; }
                    // Each terminal leaf has a literal result. A result
                    // already declared unobserved cannot export a sample.
                    has_branch = true;
                    (*condition, structure.checker_branches.get(condition))
                }
                _ => return None,
            };
            let prepared = if let Some(tree) = structure.checker_ordinary_booleans.get(&site) {
                Cow::Borrowed(tree)
            } else if let Some(comparison) = structure.checker_ordinary_integer_comparisons.get(&site) {
                Cow::Owned(B::Lexical(comparison.clone()))
            } else {
                Cow::Owned(match predicate? {
                    CheckerPredicate::Boolean(bit) => B::Constant(*bit),
                    CheckerPredicate::Integer(test) => B::Integer(test.clone()),
                    _ => return None,
                })
            };
            criteria.push(prepared);
        }
    }
    if !has_branch { return None; }
    // Only exact pattern-equivalent cells enter a proof-only body that
    // cannot export symbolic state or supply results to another modeled call. Keep
    // walking the original CFG to record each actual path and diagnostic.
    let (axes, literals) = compound_terminal_pair(criteria.iter().map(Cow::as_ref), roots)?;
    terminal_pair_partition(entry, axes, literals, &mut 0)
}

#[cfg(feature = "internal-checker")]
fn same_terminal_lexical_pair(operands: &[[usize; 2]]) -> Option<[usize; 2]> {
    let &[left, right] = operands.iter().find(|[left, right]| left != right)?;
    operands.iter().all(|&[first, second]|
        first == second || (first == left && second == right) || (first == right && second == left))
        .then_some([left, right])
}

#[cfg(feature = "internal-checker")]
fn project_callable_compound_directive<'a>(
    calls: &'a FunctionCallSites, roots: &mut IntegerRoots<'a>, path: &mut IntegerInputs,
    site: OccurrenceOrdinal, tree: Option<&super::reference::CheckerOrdinaryBoolean>,
    operation: CheckerOperation, failures: &mut Option<&mut IntegerFailureCollection<'a, '_>>,
) -> Option<()> {
    let tracker = roots.callable_history?;
    let require = operation == CheckerOperation::Require;
    // Group the pre-directive structural histories before evaluating any
    // predicate. A Narrow can fail only when *all* its group's rows fail.
    let mut survivors = IntegerInputs::default();
    for group in group_callable_rows(&path.0, |row| row.callable_history, path.0.len(), tracker)? {
        let mut work = tracker.borrow().work.get();
        let before = IntegerInputs(group.into_iter().map(|row| {
            charge_call_work(&mut work, row.len().saturating_add(1))?;
            Some(row.clone())
        }).collect::<Option<Vec<_>>>()?);
        let carries_radix = before.0.iter().any(IntegerRow::has_closed_radix);
        let carries_additive = before.0.iter().any(IntegerRow::has_additive_forms);
        let additive_guard = roots.closed_additive_guards || carries_additive;
        let [mut rejecting, mut passing] = 'prepared: {
            if require && carries_additive {
                use super::reference::CheckerOrdinaryBoolean as Bool;
                let mut atom = tree;
                let mut negated = false;
                while let Some(Bool::Not(inner)) = atom {
                    atom = Some(inner);
                    negated = !negated;
                }
                let relation = |original: IntegerRelation| if negated { original.complement() } else { original };
                let comparison = match atom {
                    Some(Bool::Integer(predicate)) => {
                        let (axis, ty) = roots.lookup(&predicate.binding)?;
                        if ty != &predicate.ty { return None; }
                        let relation = relation(IntegerRelation::from_operator(&predicate.operator)?);
                        Some(OrdinaryIntegerAtom::Literal(axis, relation, &predicate.bound))
                    }
                    Some(Bool::Lexical(compare)) => Some(OrdinaryIntegerAtom::Lexical(
                        prepared_comparison_axes(roots, compare)?, relation(compare.relation),
                    )),
                    _ => None,
                };
                if let Some(atom) = comparison {
                    let mut failing = IntegerInputs::default();
                    for row in &before.0 {
                        if row.has_additive_forms() {
                            if let Some(witness) = additive_rows::terminal_failure(row, &atom, &mut work)? {
                                failing.0.push(witness);
                            }
                        } else {
                            IntegerInputs::visit_ordinary_atom::<true>(row, &atom, [true,false], &mut work,
                                &mut |witness, _, _| {
                                    failing.0.push(witness.into_owned());
                                    Some(true)
                                })?;
                        }
                    }
                    tracker.borrow().work.set(work);
                    let span = calls.structure.checker_directives.get(&site)?.condition;
                    tracker.borrow_mut().append_rows(&mut failing, span, false)?;
                    work = tracker.borrow().work.get();
                    break 'prepared [failing, IntegerInputs::default()];
                }
            }
            break 'prepared if let Some(tree) = tree {
            use super::reference::CheckerOrdinaryBoolean as Bool;
            let condition = calls.structure.edges.get(&(
                OccurrenceParent::Expression(site), OccurrenceEdge::CallArgument(0),
            ));
            let Some(OccurrenceNode::Expression(condition)) = condition else {
                // Compact lexical diagnostics retain a typed predicate, but
                // omit its expression receipt (including simple Narrow and
                // authored output files). An atom has no left/right history
                // to invent: the prepared directive records its source span.
                if !additive_guard || !matches!(tree, Bool::Integer(_) | Bool::Constant(_) | Bool::Lexical(_)) {
                    return None;
                }
                let prepared = calls.structure.checker_directives.get(&site)?;
                let lanes = before.ordinary_boolean(tree, roots, [require, !require], &mut work, None)?;
                tracker.borrow().work.set(work);
                let [mut refusing, mut surviving] = lanes;
                tracker.borrow_mut().append_rows(&mut refusing, prepared.condition, false)?;
                tracker.borrow_mut().append_rows(&mut surviving, prepared.condition, true)?;
                work = tracker.borrow().work.get();
                // This block rejoins the same exact failure/publication
                // handling as ordinary fully retained operands.
                let result = [refusing, surviving];
                break 'prepared result;
            };
            if let Some((comparison, relation)) = single_lexical_requirement(tree).filter(|_| !additive_guard) {
                if !require { return None; }
                let [left, right] = prepared_comparison_axes(roots, comparison)?;
                let atom = OrdinaryIntegerAtom::Lexical([left, right], relation);
                let span = calls.occurrences.get(condition.0)?.span;
                if calls.structure.checker_directives.get(&site)?.condition != span { return None; }
                let mut failed = IntegerInputs::default();
                for row in &before.0 {
                    if row.has_closed_radix() {
                        if let Some(witness) = realize_radix_order_witness(row, [left, right], relation.complement(), &mut work)? {
                            failed.0.push(witness);
                            break;
                        }
                        continue;
                    }
                    // A Require only asks for the first real false witness
                    // for this structural path. Do not split its accepted
                    // domain into materialized row rectangles.
                    if IntegerInputs::visit_ordinary_atom::<true>(row, &atom, [true, false], &mut work,
                        &mut |row, _, work| {
                            if matches!(row, Cow::Borrowed(_)) { charge_call_work(work, row.len().saturating_add(1))?; }
                            failed.0.push(row.into_owned());
                            Some(true)
                        })?
                    {
                        break;
                    }
                }
                tracker.borrow().work.set(work);
                tracker.borrow_mut().append_rows(&mut failed, span, false)?;
                work = tracker.borrow().work.get();
                [failed, IntegerInputs::default()]
            } else {
                let representatives;
                let domain = if require {
                    if carries_radix {
                        if let Some(operands) = compound_lexical_operands(tree, roots) {
                            representatives = radix_lexical_representatives(&before, &operands, &mut work)?;
                            &representatives
                        } else { &before }
                    } else if let Some((axes, literals)) = compound_terminal_pair([tree], roots).filter(|_| !additive_guard) {
                        representatives = terminal_pair_partition(&before, axes, literals, &mut work)?;
                        &representatives
                    } else { &before }
                } else { &before };
                domain.ordinary_boolean(tree, roots, [require, !require],
                    &mut work, Some((calls, *condition, tracker)))?
            }
        } else {
            let predicate = calls.structure.checker_directives.get(&site)?.predicate.as_ref()?;
            // The existing shared history meter also covers each retained
            // original operand event; no other domain operation intervenes.
            let tracker_work = tracker.borrow().work;
            let [rejecting, passing] = partition_snapshot_disjunction(roots, &before, predicate, &mut work,
                |lane, span, yes, shared| {
                    tracker_work.set(*shared);
                    tracker.borrow_mut().append_rows(lane, span, yes)?;
                    *shared = tracker_work.get();
                    Some(())
                })?;
            [rejecting, passing]
        };
        };
        if carries_radix {
            if require {
                rejecting = IntegerInputs(realize_radix_rows(rejecting.0, &mut work)?);
            } else {
                passing = passing.close_radix_rows(false, &mut work)?;
            }
        }
        if carries_additive && require {
            rejecting = IntegerInputs(additive_rows::realize_rows(rejecting.0, &mut work)?);
        }
        tracker.borrow().work.set(work);
        let rejected = if require {
            // The assertion must not affect subsequent flow. Only its
            // selected failure packets carry the evaluated operand paths.
            let count = rejecting.0.len();
            group_callable_rows(rejecting.0, |row| row.callable_history, count, tracker)?
        } else if passing.is_unreachable() {
            // Report the authentic pre-Narrow witness exactly once, without
            // promoting hypothetical rejection candidates to continuations.
            let mut original = before.0;
            if carries_radix {
                original = realize_radix_rows(original, &mut work)?;
                tracker.borrow().work.set(work);
            }
            if carries_additive {
                original = additive_rows::realize_rows(original, &mut work)?;
                tracker.borrow().work.set(work);
            }
            if original.is_empty() { Vec::new() } else { vec![original] }
        } else {
            tracker.borrow().charge(passing.0.len())?;
            if tree.is_none() {
                // This prepared disjunction is a pure pair of comparisons
                // on the same scalar coordinate. Its two satisfying domains
                // enter the same checked gate; they are not different later
                // execution paths. Keep the ranges separate inside that
                // one accepted history so authored states retain all facts.
                let incoming=before.0.first()?.callable_history;
                for row in &mut passing.0 {row.callable_history=incoming;}
                let condition=calls.structure.checker_directives.get(&site)?.condition;
                tracker.borrow_mut().append_rows(&mut passing,condition,true)?;
            }
            survivors.0.extend(passing.0);
            Vec::new()
        };
        for rows in rejected {
            let witness = IntegerInputs(rows);
            let mut work = tracker.borrow().work.get();
            charge_call_work(&mut work, roots.axes.len().saturating_add(1))?;
            let equal_axes = witness.common_equal_axes_bounded(&mut work)?;
            tracker.borrow().work.set(work);
            (failures.as_deref_mut()?.sink)(IntegerCheckFailure {
                directive: site, state: witness, axes: roots.axes.clone(), equal_axes,
            });
            roots.after_startup_candidate()?;
        }
    }
    if !require { *path = survivors; }
    roots.reached_obligation = true;
    Some(())
}

/// Atomic predicates have no short-circuit events to add to a startup
/// history. Their result and witness still belong to the ordinary typed walk.
#[cfg(feature = "internal-checker")]
pub(super) fn exact_startup_ordinary_atom(structure: &OccurrenceStructure, site: OccurrenceOrdinal) -> bool {
    use super::reference::CheckerOrdinaryBoolean as Boolean;
    let mut condition = structure.checker_ordinary_booleans.get(&site);
    while let Some(Boolean::Not(operand)) = condition {
        condition = Some(operand.as_ref());
    }
    matches!(condition, Some(Boolean::Binding(_) | Boolean::Lexical(_)))
        || (condition.is_none() && structure.checker_ordinary_integer_comparisons.contains_key(&site))
}

/// A scoped contextual read is valid only after the cursor has reached
/// its declaring activation; unlike lexical atoms it requires that capability.
#[cfg(feature = "internal-checker")]
pub(super) fn exact_startup_contextual_boolean_atom(
    structure: &OccurrenceStructure, site: OccurrenceOrdinal,
) -> bool {
    use super::reference::CheckerOrdinaryBoolean as Boolean;
    let mut condition = structure.checker_ordinary_booleans.get(&site);
    while let Some(Boolean::Not(operand)) = condition {
        condition = Some(operand.as_ref());
    }
    matches!(condition, Some(Boolean::ContextualBinding(_)))
}

#[cfg(feature = "internal-checker")]
fn has_typed_lexical_order(structure:&OccurrenceStructure) -> bool {
    use super::reference::CheckerOrdinaryBoolean as Boolean;
    if !structure.checker_ordinary_integer_comparisons.is_empty() {return true;}
    let mut pending=structure.checker_ordinary_booleans.values().collect::<Vec<_>>();
    while let Some(node)=pending.pop() {
        match node {
            Boolean::Lexical(_)=>return true,
            Boolean::Not(child)=>pending.push(child),
            Boolean::And(children)|Boolean::Or(children)=>pending.extend(children.iter()),
            _=>{},
        }
    }
    false
}

#[cfg(feature = "internal-checker")]
pub(super) fn call_free_history_boolean(condition: &super::reference::CheckerOrdinaryBoolean) -> bool {
    call_free_history_boolean_with_difference(condition, false)
}

#[cfg(feature = "internal-checker")]
fn call_free_history_boolean_with_difference(condition: &super::reference::CheckerOrdinaryBoolean, difference: bool) -> bool {
    use super::reference::CheckerOrdinaryBoolean as Boolean;
    if !matches!(condition, Boolean::And(_) | Boolean::Or(_)) { return false; }
    let mut pending = vec![condition];
    while let Some(node) = pending.pop() {
        match node {
            Boolean::And(children) | Boolean::Or(children) => pending.extend(children.iter()),
            Boolean::Not(inner) => pending.push(inner),
            Boolean::Constant(_) | Boolean::Integer(_) | Boolean::Lexical(_) | Boolean::Binding(_) => {},
            Boolean::Difference(_) if difference => {},
            _ => return false,
        }
    }
    true
}

// Each leaf narrows a single prepared coordinate. Carry the signed-radix
// relation through short-circuit histories and project once per demanded
// terminal lane; never treat correlated quotient/residue marginals as pairs.
#[cfg(feature = "internal-checker")]
fn radix_unary_boolean_tree(root: &super::reference::CheckerOrdinaryBoolean) -> bool {
    use super::reference::CheckerOrdinaryBoolean as B;
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        match node {
            B::And(children) | B::Or(children) => pending.extend(children.iter()),
            B::Not(inner) => pending.push(inner),
            B::Constant(_) | B::Integer(_) => {},
            _ => return false,
        }
    }
    true
}

#[cfg(feature = "internal-checker")]
struct OrdinaryGuard {
    condition: OccurrenceOrdinal,
    next: Option<super::reference::CheckerOrdinaryBoolean>,
    frames: Vec<GuardFrame>,
    returned: Option<[IntegerInputs; 2]>,
    directive_before: Option<IntegerInputs>,
}

#[cfg(feature = "internal-checker")]
impl OrdinaryGuard {
    fn advance(&mut self, path: &mut IntegerInputs, roots: &mut IntegerRoots<'_>) -> Option<GuardProgress> {
        use super::reference::CheckerOrdinaryBoolean as Boolean;
        let mut work = roots.ordinary_comparison_work?;
        loop {
            charge_call_work(&mut work, 1)?;
            if let Some(node) = self.next.take() {
                if path.is_unreachable() {
                    self.returned = Some([IntegerInputs::default(), IntegerInputs::default()]);
                } else {
                    match node {
                        Boolean::Call(call) => {
                            roots.ordinary_comparison_work = Some(work);
                            return Some(GuardProgress::Call(call));
                        }
                        Boolean::Not(value) => {
                            self.frames.push(GuardFrame::Negate);
                            self.next = Some(*value);
                        }
                        Boolean::And(operands) => {
                            let [left, right] = *operands;
                            self.frames.push(GuardFrame::EvaluateRight { continuing: 1, right });
                            self.next = Some(left);
                        }
                        Boolean::Or(operands) => {
                            let [left, right] = *operands;
                            self.frames.push(GuardFrame::EvaluateRight { continuing: 0, right });
                            self.next = Some(left);
                        }
                        leaf => {
                            self.returned = Some(path.ordinary_boolean(&leaf, roots, [true, true], &mut work, None)?);
                            *path = IntegerInputs::default();
                        }
                    }
                }
                continue;
            }
            let mut rows = self.returned.take()?;
            match self.frames.pop() {
                Some(GuardFrame::Negate) => {
                    rows.swap(0, 1);
                    self.returned = Some(rows);
                }
                Some(GuardFrame::EvaluateRight { continuing, right }) => {
                    *path = std::mem::take(&mut rows[continuing]);
                    // Do not resolve or activate any leaf in a dead RHS.
                    if path.is_unreachable() {
                        self.returned = Some(rows);
                    } else {
                        let stop = 1 - continuing;
                        self.frames.push(GuardFrame::Merge { stop, short: std::mem::take(&mut rows[stop]) });
                        self.next = Some(right);
                    }
                }
                Some(GuardFrame::Merge { stop, mut short }) => {
                    let pushed = rows[stop].0.len();
                    if pushed != 0 {
                        let total = short.0.len().checked_add(pushed)?;
                        let relocated = if total > short.0.capacity() { short.0.len() } else { 0 };
                        charge_call_work(&mut work, pushed.saturating_add(relocated))?;
                        short.0.append(&mut rows[stop].0);
                    }
                    rows[stop] = short;
                    self.returned = Some(rows);
                }
                None => {
                    roots.ordinary_comparison_work = Some(work);
                    return Some(GuardProgress::Done(rows));
                }
            }
        }
    }
}

struct IntegerBlockCursor {
    block: BlockOrdinal,
    next: usize,
    depth: usize,
    path: IntegerInputs,
    branches: Vec<IntegerBranchFrame>,
    terminal: Vec<(BlockOrdinal, IntegerInputs, usize)>,
    #[cfg(feature = "internal-checker")]
    guard: Option<OrdinaryGuard>,
    #[cfg(feature = "internal-checker")]
    assignment_call: Option<PendingAssignmentCall>,
}

impl IntegerBlockCursor {
    fn new(block: BlockOrdinal, depth: usize, path: IntegerInputs) -> Self {
        Self { block, next: 0, depth, path, branches: Vec::new(), terminal: Vec::new(),
            #[cfg(feature = "internal-checker")]
            guard: None,
            #[cfg(feature = "internal-checker")]
            assignment_call: None,
        }
    }
}

#[cfg(feature = "internal-checker")]
fn closed_literal_float_arm(structure: &OccurrenceStructure, block: BlockOrdinal, expected: &ScalarType) -> bool {
    let Some(region) = structure.blocks.get(block.0) else { return false; };
    let [item] = region.items.as_slice() else { return false; };
    let BlockItemKind::FinalOutput(slot) = item.kind else { return false; };
    !region.unsafe_context && slot.output == 0 && matches!(expected, ScalarType::F32 | ScalarType::F64)
        && structure.checked_types.expressions.get(&slot.expression) == Some(expected)
        && structure.checker_literal_float_outputs.contains(&slot.expression)
        && structure.edges.get(&(OccurrenceParent::Block(block), OccurrenceEdge::FinalOutput {
            item: slot.item, output: 0,
        })) == Some(&OccurrenceNode::Expression(slot.expression))
}

fn plain_typed_return<'a>(
    calls: &'a FunctionCallSites, slot: &FinalOutputSlot, ty: &ScalarType, roots: &IntegerRoots<'a>,
) -> Option<IntegerReturn<'a>> {
    if let Some(value) = scalar_call_literal(&calls.structure, slot.expression, ty, false) {
        return Some(IntegerReturn::Const(value));
    }
    let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(slot.expression)? else { return None; };
    let (_, binding_type) = roots.lookup(binding)?;
    (binding_type == ty).then_some(IntegerReturn::Alias(binding))
}

fn walk_integer_block<'a, const USE_IMPORTED_BOUND: bool, const COLLECT: bool, Authored: ScopedAuthoredReturn<'a>>(
    calls: &'a FunctionCallSites,
    roots: &mut IntegerRoots<'a>,
    block: BlockOrdinal,
    path: IntegerInputs,
    root_tail: Option<&'a ScalarType>,
    returns: Option<&mut Vec<IntegerReturningPath<'a>>>,
    handle_call: &mut Option<&mut ActualCallHandler<'a, '_>>,
    failures: &mut Option<&mut IntegerFailureCollection<'a, '_>>,
    imports: &mut &mut [Option<ImportedLocal<'a>>],
    authored_return: Authored,
) -> Option<IntegerControl<'a>> {
    let mut cursor = IntegerBlockCursor::new(block, roots.axes.len(), path);
    drive_integer_block::<USE_IMPORTED_BOUND, COLLECT, _, false>(
        calls, roots, &mut cursor, root_tail, returns, handle_call, failures, imports, authored_return, false, None, None, None,
    )
}

fn drive_integer_block<'a, const USE_IMPORTED_BOUND: bool, const COLLECT: bool, Authored: ScopedAuthoredReturn<'a>, const SUSPEND_CALL: bool>(
    calls: &'a FunctionCallSites,
    roots: &mut IntegerRoots<'a>,
    cursor: &mut IntegerBlockCursor,
    root_tail: Option<&'a ScalarType>,
    mut returns: Option<&mut Vec<IntegerReturningPath<'a>>>,
    handle_call: &mut Option<&mut ActualCallHandler<'a, '_>>,
    failures: &mut Option<&mut IntegerFailureCollection<'a, '_>>,
    imports: &mut &mut [Option<ImportedLocal<'a>>],
    authored_return: Authored,
    suspend_integer: bool,
    mut return_capture_work: Option<&mut usize>,
    #[allow(unused_mut)] mut computed_returns: Option<&mut Vec<(usize, ComputedIntegerReturn)>>,
    mut discarded_return: Option<&mut bool>,
) -> Option<IntegerControl<'a>> {
    let IntegerBlockCursor { mut block, mut next, mut depth, mut path, mut branches, mut terminal,
        #[cfg(feature = "internal-checker")]
        mut guard,
        #[cfg(feature = "internal-checker")]
        mut assignment_call,
    } =
        std::mem::replace(cursor, IntegerBlockCursor::new(calls.structure.root, 0, IntegerInputs::default()));
    let structure = &calls.structure;
    #[cfg(feature = "internal-checker")]
    let grouped_terminal_cursor=Authored::OBSERVE_GROUPED_TERMINAL_SPLIT && roots.resumable_group_terminal;
    #[cfg(not(feature = "internal-checker"))]
    let grouped_terminal_cursor=false;
    let suspend_terminal=SUSPEND_CALL || grouped_terminal_cursor;
    loop {
        #[cfg(feature = "internal-checker")]
        if let Some(pending) = assignment_call.take() {
            let completed = match pending {
                PendingAssignmentCall::Exact(completed) => completed,
                PendingAssignmentCall::Parallel(pending) if SUSPEND_CALL && suspend_integer => {
                    let &(call, destination) = pending.calls.get(pending.next)?;
                    let &(binding, ty) = roots.axes.get(destination)?;
                    *cursor = IntegerBlockCursor { block, next, depth, path, branches, terminal,
                        guard, assignment_call: Some(PendingAssignmentCall::Parallel(pending)) };
                    return Some(IntegerControl::PendingCall(ExactCallEffect::Scalar {
                        call, binding: Some(binding), ty,
                    }));
                }
                _ => return None,
            };
            if !SUSPEND_CALL || !completed.ready || !roots.exact_returning_local_writes { return None; }
            if !path.is_unreachable() {
                match resume_exact_assignment(calls, roots, completed.assignment, path, block, next, depth, branches, terminal, guard)? {
                    ExactAssignmentResume::Live(cursor_state) => {
                        IntegerBlockCursor { block, next, depth, path, branches, terminal, guard, .. } = cursor_state;
                    }
                    ExactAssignmentResume::Suspended(cursor_state, effect) => {
                        *cursor = cursor_state;
                        return Some(IntegerControl::PendingCall(effect));
                    }
                }
                continue;
            }
        }

        #[cfg(feature = "internal-checker")]
        if authored_return.models_closed_radix() && path.0.iter().any(IntegerRow::has_closed_radix) {
            path = path.close_radix_rows(false, roots.ordinary_local_work.get_or_insert(0))?;
        }
        #[cfg(feature = "internal-checker")]
        if let Some(work) = &mut roots.symbolic_context_work {
            charge_partition_capture(work, &path, roots.axes.len())?;
        }
        if let Some(work) = &mut roots.unit_pair_work {
            let axes = roots.axes.len().saturating_add(1);
            *work = work.saturating_add(1).saturating_add(path.0.len().saturating_mul(axes));
        }
        if let Some(work) = &mut roots.affine_work {
            for row in &path.0 {
                *work = work.saturating_add(1);
                for relation in row.affine_classes() {
                    // A single prepared cut can split one interval. Charge both pieces, both
                    // directions of transfer, and equality-group propagation up front.
                    let intervals = row[relation.anchor].interval_count().saturating_add(1);
                    let aliases = row.equal_axes().len().saturating_add(1);
                    *work = work.saturating_add(intervals.saturating_add(aliases).saturating_mul(4).saturating_mul(relation.members.len()));
                }
            }
        }
        let region = structure.blocks.get(block.0)?;
        #[cfg(feature = "internal-checker")]
        if (Authored::OBSERVE_RUNTIME_FIXED_INDEX || roots.symbolic_context_entry_amount) && region.unsafe_context { return None; }
        let items = &region.items;
        #[cfg(feature = "internal-checker")]
        let guard_pending = guard.is_some();
        #[cfg(not(feature = "internal-checker"))]
        let guard_pending = false;
        let Some(item) = items.get(next).filter(|_| !path.is_unreachable() || guard_pending) else {
            if suspend_terminal && (root_tail.is_some() || grouped_terminal_cursor)
                && branches.is_empty() && path.is_unreachable()
            {
                if let Some((arm, incoming, arm_depth)) = terminal.pop() {
                    roots.truncate(arm_depth);
                    block = arm;
                    path = incoming;
                    next = 0;
                    continue;
                }
                if returns.as_ref().is_some_and(|paths| !paths.is_empty())
                    || computed_returns.as_ref().is_some_and(|pieces| !pieces.is_empty())
                    || discarded_return.as_deref().copied() == Some(true)
                {
                    return Some(IntegerControl::Returned);
                }
            }
            if roots.axes.len() != depth {
                path.drop_locals(depth);
                roots.truncate(depth);
            }
            let Some(mut frame) = branches.pop() else {
                return Some(IntegerControl::Continue(path));
            };
            #[cfg(feature = "internal-checker")]
            if let Some(write) = frame.value_assignment {
                // A normal selected arm must have delivered its typed output.
                // A reached Narrow may instead have removed the entire row.
                if !path.is_unreachable() || roots.axes.len() < write.scope_depth { return None; }
                path.drop_locals(write.scope_depth);
                roots.truncate(write.scope_depth);
                block = frame.block;
                next = frame.next;
                depth = frame.depth;
                continue;
            }
            if let Some((alternate_block, alternate_path)) = frame.alternate.take() {
                if let Some(alternate_block) = alternate_block {
                    frame.first = Some(path);
                    branches.push(frame);
                    block = alternate_block;
                    next = 0;
                    depth = roots.axes.len();
                    path = alternate_path;
                    continue;
                }
                #[cfg(feature = "internal-checker")]
                if !frame.keep_arm_rows && !path.is_unreachable() && !alternate_path.is_unreachable() {
                    path.charge_local_alias_work(&mut roots.ordinary_local_work, 2)?;
                    alternate_path.charge_local_alias_work(&mut roots.ordinary_local_work, 2)?;
                }
                if frame.keep_arm_rows {
                    path.0.extend(alternate_path.0);
                } else {
                    path = path.join_equal(alternate_path, frame.axis);
                }
            } else if let Some(mut first) = frame.first {
                #[cfg(feature = "internal-checker")]
                if !frame.keep_arm_rows && !path.is_unreachable() && !first.is_unreachable() {
                    path.charge_local_alias_work(&mut roots.ordinary_local_work, 2)?;
                    first.charge_local_alias_work(&mut roots.ordinary_local_work, 2)?;
                }
                if frame.keep_arm_rows {
                    first.0.extend(path.0);
                    path = first;
                } else {
                    path = first.join_equal(path, frame.axis);
                }
            }
            block = frame.block;
            next = frame.next;
            depth = frame.depth;
            continue;
        };
        #[cfg(all(test, feature = "internal-checker"))]
        if roots.callable_history.is_some_and(|tracker| tracker.borrow().shared) {
            PROJECTED_ITEM_VISITS.with(|count| count.set(count.get()+1));
        }
        next += 1;
        #[cfg(feature = "internal-checker")]
        if roots.linked_access_body {
            if let BlockItemKind::Evaluation { expression } = item.kind {
                if matches!(calls.resolved_call_site(expression).map(|call| &call.target),
                    Some(super::ResolvedCallTarget::Core(super::CoreOperationId::SystemPanic)))
                {
                    // A reached trap ends this actual Check row. Never
                    // invoke runtime/host code or return permission to read.
                    path = IntegerInputs::default();
                    continue;
                }
            }
        }
        let tail = if branches.is_empty() { root_tail } else { None };
        // A closed contextual owner may retain a required proof observation
        // after the authored search has stopped. A Require cannot change the
        // feasible typed row; a Narrow still must prune it before the call.
        #[cfg(feature = "internal-checker")]
        if roots.startup_trace.as_ref().is_some_and(|(_, trace)| trace.borrow().proof_only_continuation()) {
            if let BlockItemKind::Evaluation { expression } = item.kind {
                if let Some(directive) = structure.checker_directives.get(&expression) {
                    if directive.operation == CheckerOperation::Require {
                        // This read-only checked assertion cannot alter the
                        // feasible call row. The authored prefix is complete;
                        // no later hypothetical operand can get an output slot.
                        continue;
                    }
                    let predicate = directive.predicate.as_ref()?;
                    if !matches!(predicate, CheckerPredicate::Boolean(_) | CheckerPredicate::Integer(_)) { return None; }
                    path = path.split(roots, predicate)?.0;
                    continue;
                }
            }
        }
        #[cfg(feature = "internal-checker")]
        let mut evaluated_guard = {
            let mut result = (None, None);
            if (SUSPEND_CALL && suspend_integer || roots.allow_projected_guard_calls)
                && roots.ordinary_comparison_work.is_some()
                && (!structure.checker_ordinary_call_guards.is_empty()
                    || (SUSPEND_CALL && !structure.checker_ordinary_directive_calls.is_empty()))
            {
                let condition = match &item.kind {
                    BlockItemKind::Evaluation { expression }
                        if SUSPEND_CALL && structure.checker_ordinary_directive_calls.contains_key(expression) =>
                        Some(*expression),
                    BlockItemKind::Evaluation { expression } => match calls.conditionals.get(expression) {
                        Some(ConditionalRegion::Unit { condition, .. }) => Some(*condition),
                        Some(ConditionalRegion::Value { condition, .. })
                            if structure.checked_types.expressions.get(expression) == Some(&ScalarType::Unit) =>
                        {
                            Some(*condition)
                        }
                        _ => None,
                    },
                    BlockItemKind::FinalOutput(slot) if tail.is_some() => match calls.conditionals.get(&slot.expression) {
                        Some(ConditionalRegion::Value { condition, .. }) => Some(*condition),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some((condition, nodes)) = condition.and_then(|condition|
                    structure.checker_ordinary_call_guards.get(&condition).copied()
                        .or_else(|| structure.checker_ordinary_directive_calls.contains_key(&condition).then_some(1))
                        .map(|nodes| (condition, nodes)))
                {
                    if guard.is_none() {
                        let work = roots.ordinary_comparison_work.as_mut()?;
                        charge_call_work(work, nodes)?;
                        let (boolean, directive_before) = if structure.checker_ordinary_directive_calls.contains_key(&condition) {
                            charge_partition_capture(work, &path, roots.axes.len())?;
                            (super::reference::CheckerOrdinaryBoolean::Call(condition), Some(IntegerInputs(path.0.clone())))
                        } else {
                            (structure.checker_ordinary_booleans.get(&condition)?.clone(), None)
                        };
                        guard = Some(OrdinaryGuard {
                            condition, next: Some(boolean), frames: Vec::new(), returned: None, directive_before,
                        });
                    }
                    let active = guard.as_mut()?;
                    if active.condition != condition { return None; }
                    match active.advance(&mut path, roots)? {
                        GuardProgress::Call(call) => {
                            *cursor = IntegerBlockCursor {
                                block, next: next.checked_sub(1)?, depth, path, branches, terminal, guard, assignment_call: None };
                            return Some(IntegerControl::PendingCall(ExactCallEffect::Scalar {
                                call, binding: None, ty: &ScalarType::Bool,
                            }));
                        }
                        GuardProgress::Done(rows) => {
                            result = (Some(rows), active.directive_before.take());
                            guard = None;
                        }
                    }
                } else if guard.is_some() { return None; }
            }
            result
        };
        match item.kind {
            BlockItemKind::Evaluation { expression } => {
                #[cfg(feature = "internal-checker")]
                if Authored::OBSERVE_RESULT_PAIR {
                    if let Some(PlainNameIdentity::Lexical(binding)) = calls.prepared_plain_name(expression) {
                        if let Some((_, ty)) = roots.lookup(binding) {
                            if is_integer_type(ty) && structure.checked_types.expressions.get(&expression) == Some(ty) {
                                // This original typed by-value read has no
                                // return effect. No call or computed operand
                                // can be erased under this permission.
                                continue;
                            }
                        }
                    }
                }
                #[cfg(feature = "internal-checker")]
                if roots.callable_history.is_some() && calls.discarded_float_formal_read(expression) {
                    // The planner and executor use exactly the same typed identity.
                    continue;
                }
                if let Some(directive) = structure.checker_directives.get(&expression) {
                    #[cfg(feature = "internal-checker")]
                    if COLLECT && (roots.closed_additive_guards
                        || path.0.iter().any(|row| row.additive_sum_facts.is_some()))
                    {

                        use super::reference::CheckerOrdinaryBoolean as Bool;
                        let synthetic;
                        let tree = if let Some(prepared) = structure.checker_ordinary_booleans.get(&expression) {
                            prepared
                        } else {
                            synthetic = match directive.predicate.as_ref() {
                                Some(CheckerPredicate::Boolean(value)) => Bool::Constant(*value),
                                Some(CheckerPredicate::Integer(atom)) => Bool::Integer(atom.clone()),
                                _ => Bool::Lexical(structure.checker_ordinary_integer_comparisons.get(&expression)?.clone()),
                            };
                            &synthetic
                        };
                        project_callable_compound_directive(calls, roots, &mut path,
                            expression, Some(tree), directive.operation, failures)?;
                        continue;
                    }
                    #[cfg(feature = "internal-checker")]
                    if COLLECT && authored_return.models_closed_radix()
                        && path.0.iter().any(IntegerRow::has_closed_radix)
                        && matches!(directive.predicate,
                            Some(CheckerPredicate::Boolean(_) | CheckerPredicate::Integer(_)))
                    {
                        let histories = roots.callable_history?;
                        let predicate = directive.predicate.as_ref()?;
                        roots.reached_obligation = true;
                        let mut continuation = IntegerInputs::default();
                        for group in group_callable_rows(&path.0, |row| row.callable_history, path.0.len(), histories)? {
                            let mut rejected = IntegerInputs::default();
                            let mut narrowed = IntegerInputs::default();
                            for row in group {
                                histories.borrow().charge(row.len().saturating_add(1))?;
                                let source = IntegerInputs(vec![row.clone()]);
                                match directive.operation {
                                    CheckerOperation::Require =>
                                        rejected.0.extend(source.failing_witness(roots, predicate)?.0),
                                    CheckerOperation::Narrow => {
                                        let (accepts, refuses, _) = source.split(roots, predicate)?;
                                        let work = roots.ordinary_local_work.get_or_insert(0);
                                        narrowed.0.extend(accepts.close_radix_rows(false, work)?.0);
                                        rejected.0.extend(refuses.0);
                                    }
                                }
                            }
                            if !narrowed.is_unreachable() {
                                // A narrowing selects feasible states from
                                // this exact history; its other states are
                                // not failed paths when one state survives.
                                continuation.0.extend(narrowed.0);
                                continue;
                            }
                            let work = roots.ordinary_local_work.get_or_insert(0);
                            let witnesses = IntegerInputs(realize_radix_rows(rejected.0, work)?);
                            if !witnesses.is_unreachable() {
                                let tracker = histories.borrow();
                                tracker.charge(roots.axes.len().saturating_add(1))?;
                                let mut work = tracker.work.get();
                                let equal_axes = witnesses.common_equal_axes_bounded(&mut work)?;
                                tracker.work.set(work);
                                drop(tracker);
                                (failures.as_deref_mut()?.sink)(IntegerCheckFailure {
                                    directive: expression, equal_axes, state: witnesses, axes: roots.axes.clone(),
                                });
                                roots.after_startup_candidate()?;
                            }
                        }
                        if directive.operation == CheckerOperation::Narrow { path = continuation; }
                        continue;
                    }
                    #[cfg(feature = "internal-checker")]
                    if COLLECT && authored_return.models_closed_radix()
                        && path.0.iter().any(IntegerRow::has_closed_radix)
                    {
                        if let Some(tree) = structure.checker_ordinary_booleans.get(&expression)
                            .filter(|tree| radix_unary_boolean_tree(tree))
                        {
                            project_callable_compound_directive(calls, roots, &mut path,
                                expression, Some(tree), directive.operation, failures)?;
                            continue;
                        }
                    }
                    #[cfg(feature = "internal-checker")]
                    if COLLECT && authored_return.models_closed_radix()
                        && roots.callable_history.is_some() && path.0.iter().any(IntegerRow::has_closed_radix) && directive.operation == CheckerOperation::Require
                    {
                        if let Some(comparison) = structure.checker_ordinary_integer_comparisons.get(&expression) {
                            let axes = prepared_comparison_axes(roots, comparison)?;
                            if path.0.iter().all(|row| !row.has_closed_radix() || radix_order_endpoints(row, axes).is_some()) {
                                let tree = super::reference::CheckerOrdinaryBoolean::Lexical(comparison.clone());
                                project_callable_compound_directive(calls, roots, &mut path, expression,
                                    Some(&tree), directive.operation, failures)?;
                                continue;
                            }
                        }
                        if let Some(tree) = structure.checker_ordinary_booleans.get(&expression)
                            {
                            if let Some((comparison, _)) = single_lexical_requirement(tree) {
                                let axes = prepared_comparison_axes(roots, comparison)?;
                                if path.0.iter().all(|row| !row.has_closed_radix() || radix_order_endpoints(row, axes).is_some()) {
                                    project_callable_compound_directive(calls, roots, &mut path, expression,
                                        Some(tree), directive.operation, failures)?;
                                    continue;
                                }
                            }
                            if compound_lexical_operands(tree, roots).is_some_and(|operands| path.0.iter()
                                .all(|row| !row.has_closed_radix()
                                    || operands.iter().all(|axes| radix_order_endpoints(row, *axes).is_some())))
                            {
                                project_callable_compound_directive(calls, roots, &mut path, expression,
                                    Some(tree), directive.operation, failures)?;
                                continue;
                            }
                        }
                    }
                    // Expand only after enclosing guards have narrowed the
                    // source. No witness may use independent marginals.
                    #[cfg(feature = "internal-checker")]
                    if authored_return.models_closed_radix() && path.0.iter().any(IntegerRow::has_closed_radix) {
                        path = path.close_radix_rows(true, roots.ordinary_local_work.get_or_insert(0))?;
                        if path.0.iter().any(IntegerRow::has_closed_radix) { return None; }
                        if path.is_unreachable() { continue; }
                    }
                    #[cfg(feature = "internal-checker")]
                    if COLLECT && matches!(directive.predicate, Some(CheckerPredicate::DirectiveDisjunction { .. })) {
                        let predicate = directive.predicate.as_ref()?;
                        let snapshot_narrow = roots.allow_snapshot_history && directive.operation == CheckerOperation::Narrow;
                        if roots.callable_history.is_some() {
                            project_callable_compound_directive(calls, roots, &mut path, expression, None, directive.operation, failures)?;
                            continue;
                        }
                        if let Some((source, trace)) = roots.startup_trace.as_ref().filter(|(_, trace)|
                            snapshot_narrow || trace.borrow().admits_typed_ordinary_startup()) {
                            // Startup begins with concrete arguments. Replay
                            // the typed short-circuit decision on that exact
                            // row, not on an interval projection of its axes.
                            let [row] = path.0.as_slice() else { return None; };
                            if row.iter().any(|domain| domain.singleton_value().is_none()) || evaluated_guard.1.is_some() {
                                return None;
                            }
                            let mut budget = roots.ordinary_comparison_work.unwrap_or(0);
                            let mut events = Vec::with_capacity(2);
                            let [rejecting, passing] = partition_snapshot_disjunction(roots, &path, predicate, &mut budget,
                                |lane, span, taken, shared| {
                                    if !lane.is_unreachable() {
                                        charge_call_work(shared, 1)?;
                                        events.push((span, taken));
                                    }
                                    Some(())
                                })?;
                            roots.ordinary_comparison_work = Some(budget);
                            roots.reached_obligation = true;
                            if passing.is_unreachable() == rejecting.is_unreachable() { return None; }
                            let branches = events.len();
                            if passing.is_unreachable() || directive.operation == CheckerOperation::Narrow {
                                for (span, taken) in events {
                                    trace.borrow_mut().branch(wosy_syntax::SourceSpan::new((*source).clone(), span), taken)?;
                                }
                            }
                            if passing.is_unreachable() {
                                let witness = if directive.operation == CheckerOperation::Narrow {
                                    std::mem::take(&mut path)
                                } else {
                                    rejecting
                                };
                                (failures.as_deref_mut()?.sink)(IntegerCheckFailure {
                                    directive: expression, equal_axes: witness.common_equal_axes(), state: witness, axes: roots.axes.clone(),
                                });
                                trace.borrow_mut().discard_predicate_branches(branches)?;
                                roots.after_startup_candidate()?;
                            } else if directive.operation == CheckerOperation::Narrow {
                                path = passing;
                            }
                            continue;
                        }
                    }
                    #[cfg(feature = "internal-checker")]
                    if COLLECT && evaluated_guard.1.is_none() {
                        if let (Some((source, trace)), Some(tree)) = (
                            roots.startup_trace.as_ref().filter(|(_, trace)|
                                trace.borrow().admits_typed_ordinary_startup()),
                            structure.checker_ordinary_booleans.get(&expression).filter(|tree|
                                call_free_history_boolean(tree)),
                        ) {
                            // Consume the prepared original predicate and
                            // retain only atoms visited in its exact row.
                            let [row] = path.0.as_slice() else { return None; };
                            let mut work = roots.ordinary_comparison_work?;
                            charge_call_work(&mut work, row.len())?;
                            if row.iter().any(|domain| domain.singleton_value().is_none()) { return None; }
                            let OccurrenceNode::Expression(argument) = *structure.edges.get(&(
                                OccurrenceParent::Expression(expression), OccurrenceEdge::CallArgument(0),
                            ))? else { return None; };
                            if calls.occurrences.get(argument.0)?.span != directive.condition { return None; }
                            let mut events = Vec::new();
                            let [rejected, accepted] = path.ordinary_boolean_recorded(
                                tree, roots, [true, true], &mut work, Some((calls, argument)),
                                |span, rows, work| {
                                    let result = match (rows[0].0.as_slice(), rows[1].0.as_slice()) {
                                        ([_], []) => false, ([], [_]) => true, _ => return None,
                                    };
                                    charge_call_work(work, 1)?;
                                    events.push((span, result));
                                    Some(())
                                })?;
                            if rejected.is_unreachable() == accepted.is_unreachable() { return None; }
                            roots.reached_obligation = true;
                            let require = directive.operation == CheckerOperation::Require;
                            let branches = events.len();
                            if !require || !rejected.is_unreachable() {
                                for (span, taken) in events {
                                    trace.borrow_mut().branch(wosy_syntax::SourceSpan::new((*source).clone(), span), taken)?;
                                }
                            }
                            if !rejected.is_unreachable() {
                                let witness = if require { rejected } else { std::mem::take(&mut path) };
                                let equal_axes = witness.common_equal_axes_bounded(&mut work)?;
                                charge_call_work(&mut work, roots.axes.len())?;
                                (failures.as_deref_mut()?.sink)(IntegerCheckFailure {
                                    directive: expression, equal_axes, state: witness, axes: roots.axes.clone(),
                                });
                                trace.borrow_mut().discard_predicate_branches(branches)?;
                                roots.after_startup_candidate()?;
                            } else if !require {
                                path = accepted;
                            }
                            roots.ordinary_comparison_work = Some(work);
                            continue;
                        }
                    }
                    #[cfg(feature = "internal-checker")]
                    if let Some((_, trace)) = &roots.startup_trace {
                        let exact_row = path.0.len() == 1
                            && path.0[0].iter().all(|domain| domain.singleton_value().is_some());
                        let ordinary = roots.ordinary_comparison_work.is_some()
                            && trace.borrow().admits_typed_ordinary_startup()
                            && (exact_row || (directive.operation == CheckerOperation::Require && roots.linked_access_body))
                            && (exact_startup_ordinary_atom(structure, expression)
                                || (roots.allow_exact_contextual_bool && exact_row
                                    && exact_startup_contextual_boolean_atom(structure, expression)));
                        let exact_bare_call = trace.borrow().admits_typed_ordinary_startup()
                            && structure.checker_ordinary_directive_calls.contains_key(&expression)
                            && evaluated_guard.1.as_ref().is_some_and(|before|
                                matches!(before.0.as_slice(), [row]
                                    if row.iter().all(|domain| domain.singleton_value().is_some())))
                            && evaluated_guard.0.as_ref().is_some_and(|[rejected, accepted]|
                                rejected.is_unreachable() != accepted.is_unreachable());
                        if !exact_bare_call && (evaluated_guard.1.is_some() || !(ordinary ||
                            matches!(directive.predicate, Some(CheckerPredicate::Boolean(_) | CheckerPredicate::Integer(_)))))
                        { return None; }
                    }
                    #[cfg(feature = "internal-checker")]
                    if evaluated_guard.1.is_some() {
                        let [rejected, accepted] = evaluated_guard.0.take()?;
                        let before = evaluated_guard.1.take()?;
                        if !COLLECT { return None; }
                        roots.reached_obligation = true;
                        let failing = if directive.operation == CheckerOperation::Require {
                            path = before;
                            rejected
                        } else if accepted.is_unreachable() {
                            before
                        } else {
                            path = accepted;
                            IntegerInputs::default()
                        };
                        if !failing.is_unreachable() {
                            let work = roots.ordinary_comparison_work.as_mut()?;
                            let equal_axes = failing.common_equal_axes_bounded(work)?;
                            charge_call_work(work, roots.axes.len())?;
                            (failures.as_deref_mut()?.sink)(IntegerCheckFailure {
                                directive: expression, equal_axes, state: failing, axes: roots.axes.clone(),
                            });
                            #[cfg(feature = "internal-checker")]
                            roots.after_startup_candidate()?;
                        }
                        continue;
                    }
                    #[cfg(feature = "internal-checker")]
                    if COLLECT && authored_return.discards_closed_float_output()
                        && roots.callable_history.is_some() && directive.operation == CheckerOperation::Require
                    {
                        if let Some(comparison) = structure.checker_ordinary_integer_comparisons.get(&expression) {
                            let tree = super::reference::CheckerOrdinaryBoolean::Lexical(comparison.clone());
                            project_callable_compound_directive(calls, roots, &mut path, expression,
                                Some(&tree), directive.operation, failures)?;
                            continue;
                        }
                        if let Some(tree) = structure.checker_ordinary_booleans.get(&expression)
                            .filter(|tree| single_lexical_requirement(tree).is_some())
                        {
                            project_callable_compound_directive(calls, roots, &mut path, expression,
                                Some(tree), directive.operation, failures)?;
                            continue;
                        }
                    }
                    #[cfg(feature = "internal-checker")]
                    if COLLECT && roots.ordinary_comparison_work.is_some()
                        && structure.checker_ordinary_integer_comparisons.contains_key(&expression)
                    {
                        if let Some(tracker)=roots.callable_history {
                            if path.0.first().is_some_and(|first|
                                path.0.iter().any(|other|other.callable_history!=first.callable_history))
                            {
                                let require=directive.operation==CheckerOperation::Require;
                                let count=path.0.len();
                                let groups=group_callable_rows(std::mem::take(&mut path.0),
                                    |row|row.callable_history,count,tracker)?;
                                let mut continued=Vec::new();
                                for group in groups {
                                    let original=IntegerInputs(group);
                                    let [rejected,accepted]=original.ordinary_predicate_at(
                                        structure,expression,roots,[require,!require])??;
                                    roots.reached_obligation=true;
                                    let witness=if require {
                                        continued.extend(original.0);
                                        rejected
                                    } else if accepted.is_unreachable() {original} else {
                                        continued.extend(accepted.0);
                                        IntegerInputs::default()
                                    };
                                    if !witness.is_unreachable() {
                                        let mut fuel=tracker.borrow().work.get();
                                        let equal_axes=witness.common_equal_axes_bounded(&mut fuel)?;
                                        charge_call_work(&mut fuel,roots.axes.len())?;
                                        tracker.borrow().work.set(fuel);
                                        (failures.as_deref_mut()?.sink)(IntegerCheckFailure {
                                            directive:expression,equal_axes,state:witness,axes:roots.axes.clone(),
                                        });
                                        roots.after_startup_candidate()?;
                                        if tracker.borrow().stopped {break;}
                                    }
                                }
                                path=IntegerInputs(continued);
                                continue;
                            }
                        }
                    }
                    #[cfg(feature = "internal-checker")]
                    if COLLECT && roots.ordinary_comparison_work.is_some()
                        && !(authored_return.discards_closed_float_output() && structure.checker_ordinary_booleans.get(&expression)
                            .is_some_and(call_free_history_boolean))
                    {
                        let require = directive.operation == CheckerOperation::Require;
                        if let Some([rejected, accepted]) = path.ordinary_predicate_at(
                            structure, expression, roots, [require, !require],
                        )? {
                            roots.reached_obligation = true;
                            let failing = if require { rejected } else if accepted.is_unreachable() {
                                std::mem::take(&mut path)
                            } else {
                                path = accepted;
                                IntegerInputs::default()
                            };
                            if !failing.is_unreachable() {
                                let work = roots.ordinary_comparison_work.as_mut()?;
                                let equal_axes = failing.common_equal_axes_bounded(work)?;
                                charge_call_work(work, roots.axes.len())?;
                                (failures.as_deref_mut()?.sink)(IntegerCheckFailure {
                                    directive: expression, equal_axes, state: failing, axes: roots.axes.clone(),
                                });
                                #[cfg(feature = "internal-checker")]
                                roots.after_startup_candidate()?;
                            }
                            continue;
                        }
                    }
                    #[cfg(feature = "internal-checker")]
                    if COLLECT && roots.callable_history.is_some() {
                        if let Some(tree) = structure.checker_ordinary_booleans.get(&expression).filter(|tree|
                            call_free_history_boolean(tree))
                        {
                            project_callable_compound_directive(calls, roots, &mut path, expression, Some(tree), directive.operation, failures)?;
                            continue;
                        }
                    }
                    let predicate = directive.predicate.as_ref()?;
                    #[cfg(feature = "internal-checker")]
                    if roots.projected_narrow_integer {
                        path.charge_projected_integer_directive(roots, predicate)?;
                    }
                    roots.reached_obligation = true;
                    #[cfg(feature = "internal-checker")]
                    if matches!(predicate, CheckerPredicate::Integer(_) | CheckerPredicate::DirectiveDisjunction { .. }) {
                        path.charge_local_alias_work(&mut roots.ordinary_local_work, 2)?;
                    }
                    if let (true, CheckerPredicate::DirectiveDisjunction { binding, ty, atoms, .. }) = (COLLECT, predicate) {
                        let (axis, actual_type) = roots.lookup(binding)?;
                        if ty != actual_type {
                            return None;
                        }
                        let (minimum, maximum) = super::typecheck::integer_bounds(ty)?;
                        let cuts = directive_disjunction_cuts(atoms, (&minimum, &maximum))?;
                        if let Some(work) = &mut roots.affine_work {
                            path.charge_affine_disjunction(axis, &cuts, directive.operation == CheckerOperation::Require, work)?;
                        }
                        #[allow(unused_mut)]
                        let mut failing = match directive.operation {
                            CheckerOperation::Require => path.disjunction_failure_witness(axis, &cuts),
                            CheckerOperation::Narrow => path.narrow_disjunction_or_witness(axis, &cuts),
                        };
                        #[cfg(feature = "internal-checker")]
                        {
                            if directive.operation == CheckerOperation::Narrow
                                && path.0.iter().any(IntegerRow::symbolic_order)
                            {
                                path=path.refresh_order_domains()?;
                            }
                            if failing.0.iter().any(IntegerRow::symbolic_order) {
                                failing=failing.refresh_order_domains()?;
                            }
                        }
                        if !failing.is_unreachable() {
                            (failures.as_deref_mut()?.sink)(IntegerCheckFailure {
                                directive: expression, equal_axes: failing.common_equal_axes(), state: failing, axes: roots.axes.clone(),
                            });
                            #[cfg(feature = "internal-checker")]
                            roots.after_startup_candidate()?;
                        }
                        continue;
                    }
                    #[cfg(feature = "internal-checker")]
                    if let Some(histories) = roots.callable_history {
                        if !COLLECT { return None; }
                        let axis = match predicate {
                            CheckerPredicate::Boolean(_) => None,
                            CheckerPredicate::Integer(predicate) => Some(roots.lookup(&predicate.binding)?.0),
                            _ => return None,
                        };
                        let mut emit = |rejecting: IntegerInputs| {
                            let tracker = histories.borrow();
                            tracker.charge(roots.axes.len().saturating_add(1))?;
                            let mut work = tracker.work.get();
                            let equal_axes = rejecting.common_equal_axes_bounded(&mut work)?;
                            tracker.work.set(work);
                            drop(tracker);
                            (failures.as_deref_mut()?.sink)(IntegerCheckFailure {
                                directive: expression, equal_axes,
                                state: rejecting, axes: roots.axes.clone(),
                            });
                            roots.after_startup_candidate()
                        };
                        let charge_row = |row: &IntegerRow| {
                            let cuts = axis.and_then(|axis| row.get(axis)).map_or(0, |set| set.intervals().len());
                            histories.borrow().charge(
                                row.len().saturating_add(cuts.saturating_mul(2)).saturating_add(1))
                        };
                        if directive.operation == CheckerOperation::Require {
                            // Index already materialized rows in encounter
                            // order; never project a later path after cutoff.
                            for group in group_callable_rows(&path.0, |row| row.callable_history, path.0.len(), histories)? {
                                let mut rejecting = IntegerInputs::default();
                                for row in group {
                                    charge_row(row)?;
                                    let candidate = IntegerInputs(vec![row.clone()]);
                                    rejecting.0.extend(candidate.failing_witness(roots, predicate)?.0);
                                }
                                if !rejecting.is_unreachable() { emit(rejecting)?; }
                            }
                        } else {
                            // A Narrow is refuted only if none of the rows of
                            // the same structural history can satisfy it.
                            // Index groups in encounter order, not hash order.
                            histories.borrow().charge(path.0.len())?;
                            let mut order = HashMap::new();
                            let mut groups = Vec::<IntegerInputs>::new();
                            for row in std::mem::take(&mut path.0) {
                                let group = *order.entry(row.callable_history).or_insert_with(|| {
                                    let index = groups.len();
                                    groups.push(IntegerInputs::default());
                                    index
                                });
                                groups[group].0.push(row);
                            }
                            for group in groups {
                                for row in &group.0 { charge_row(row)?; }
                                let (passing, failing, _) = group.split(roots, predicate)?;
                                if let Some(prunes) = &roots.projected_history_prunes {
                                    let mut prunes = prunes.borrow_mut();
                                    for row in &failing.0 {
                                        let pruned = row.entry_domain(0);
                                        histories.borrow().charge(1 + pruned.interval_count())?;
                                        prunes.push(Rc::clone(pruned));
                                    }
                                }
                                if passing.is_unreachable() {
                                    if !failing.is_unreachable() { emit(failing)?; }
                                } else {
                                    histories.borrow().charge(passing.0.len())?;
                                    path.0.extend(passing.0);
                                }
                            }
                        }
                        continue;
                    }
                    if COLLECT && directive.operation == CheckerOperation::Require {
                        let failing = path.failing_witness(roots, predicate)?;
                        if !failing.is_unreachable() {
                            (failures.as_deref_mut()?.sink)(IntegerCheckFailure {
                                directive: expression, equal_axes: failing.common_equal_axes(), state: failing, axes: roots.axes.clone(),
                            });
                            #[cfg(feature = "internal-checker")]
                            roots.after_startup_candidate()?;
                        }
                        continue;
                    }
                    let (passing, failing, _) = path.split(roots, predicate)?;
                    if directive.operation.rejects(!passing.is_unreachable(), !failing.is_unreachable()) {
                        let failure = IntegerCheckFailure {
                            directive: expression, equal_axes: failing.common_equal_axes(), state: failing, axes: roots.axes.clone(),
                        };
                        if COLLECT {
                            (failures.as_deref_mut()?.sink)(failure);
                            #[cfg(feature = "internal-checker")]
                            roots.after_startup_candidate()?;
                        } else {
                            return Some(IntegerControl::Fail(failure));
                        }
                    }
                    path = passing;
                } else if structure.checker_direct_targets.contains_key(&expression) {
                    if roots.park_history_call(expression) || SUSPEND_CALL {
                        *cursor = IntegerBlockCursor { block, next, depth, path, branches, terminal,
                            #[cfg(feature = "internal-checker")] guard,
                            #[cfg(feature = "internal-checker")] assignment_call: None,
                        };
                        return Some(IntegerControl::PendingCall(ExactCallEffect::Unit(expression)));
                    }
                    let handle = handle_call.as_mut()?;
                    let signature = calls.checked_call_signatures.get(&expression)?;
                    #[cfg(feature = "internal-checker")]
                    if let Some(histories) = roots.callable_history {
                        if !COLLECT { return None; }
                        let span = calls.occurrences.get(expression.0)?.span;
                        let mut survivors = IntegerInputs::default();
                        let offset = std::mem::take(&mut roots.ready_callback_argument_offset);
                        for (index, mut row) in std::mem::take(&mut path.0).into_iter().enumerate() {
                            let computed = if roots.ready_unit_arguments.front().is_some_and(|(row,_)| *row == index) {
                                roots.ready_unit_arguments.pop_front()?.1
                            } else { Vec::new() };
                            let mut tracker = histories.borrow_mut();
                            tracker.charge(row.len().saturating_add(3))?;
                            let call = tracker.boundary(span, false);
                            tracker.append(&mut row, call);
                            if !tracker.shared { tracker.outgoing_call = Some(tracker.steps(row.callable_history)?); }
                            drop(tracker);
                            let input = IntegerInputs(vec![row]);
                            let mut spent = histories.borrow().work.get();
                            let operands = projected_unit_operands(calls, expression, signature, roots, &input, &computed, &mut spent, offset)?;
                            histories.borrow().work.set(spent);
                            let projected = ProjectedUnitHistory { operands: &operands, row: input.0.first()? };
                            let domains_count = operands.len();
                            let is_projected = operands.iter().any(|arg| matches!(arg, CallableHistoryOperand::Axis(..)));
                            if !matches!(handle(calls, expression, signature, NestedIntegerArgument::UnitHistory(projected), &ScalarType::Unit)?, ActualCallResult::Unit) {
                                return None;
                            }
                            let mut tracker = histories.borrow_mut();
                            let pieces = tracker.received_unit_paths.take()?;
                            if !is_projected && pieces.len() > 1 { return None; }
                            let returned = tracker.boundary(span, true);
                            for piece in pieces {
                                let original = input.0.first()?;
                                if piece.domains.len() != domains_count { return None; }
                                tracker.charge(original.len().saturating_add(1))?;
                                let mut next = original.clone();
                                next.storage = piece.storage;
                                let mut applied = HashMap::<usize, Rc<IntegerSet>>::new();
                                for (operand, domain) in operands.iter().copied().zip(piece.domains) {
                                    tracker.charge(domain.interval_count().saturating_add(1))?;
                                    match operand {
                                        CallableHistoryOperand::Axis(_, axis) => {
                                            let entry = original.get(axis)?;
                                            let mut cost = entry.interval_count();
                                            original.charge_affine_replacement(axis, domain.interval_count(), &mut cost)?;
                                            tracker.charge(cost.saturating_add(original.equal_axes().len()))?;
                                            if domain.is_empty() || !domain.is_subset_of(entry) { return None; }
                                            let canonical = original.canonical_axis(axis);
                                            if let Some(previous) = applied.get(&canonical) {
                                                if previous.as_ref() != domain.as_ref() { return None; }
                                            } else {
                                                applied.insert(canonical, Rc::clone(&domain));
                                                next.replace_domain(axis, domain);
                                            }
                                        }
                                        CallableHistoryOperand::Exact((_, value)) if domain.singleton_value() == Some(value) => {}
                                        _ => return None,
                                    }
                                }
                                // A nested receipt must narrow all returned
                                // affine companions to the same caller row.
                                if applied.iter().any(|(&axis, domain)| next.get(axis) != Some(domain)) {
                                    return None;
                                }
                                let mut fuel=tracker.work.get();
                                let mut required=Vec::new();
                                for edge in piece.orders {
                                    match (operands.get(edge.left)?,operands.get(edge.right)?) {
                                        (CallableHistoryOperand::Axis(_,left),CallableHistoryOperand::Axis(_,right))=>
                                            required.push(edge.remap(*left,*right)),
                                        // The selected domains already carry every consequence
                                        // involving an original literal.
                                        _=>{},
                                    }
                                }
                                let closed=next.normalize_orders(&required,&mut fuel)?;
                                for next in closed.0 {
                                    let sums=piece.sum_facts.as_deref().map(Vec::as_slice);
                                    let Some(mut next)=additive_rows::merge_returned_sums(
                                        next, &operands, sums, roots.parameters, &mut fuel)?
                                        else {continue;};
                                    tracker.work.set(fuel);
                                    tracker.resume_history(&mut next, &piece.steps)?;
                                    tracker.append(&mut next, returned.clone());
                                    fuel=tracker.work.get();
                                    survivors.0.push(next);
                                }
                                tracker.work.set(fuel);
                            }
                        }
                        path = survivors;
                        continue;
                    }
                    let project = COLLECT && failures.as_ref().is_some_and(|collection| collection.allow_projected_calls);
                    let argument = if COLLECT && signature.parameters.len() == 2 {
                        nested_pair_argument(calls, expression, roots, &path, project, false, false, false, None)?
                    } else {
                        actual_nested_argument(calls, expression, roots, &path, project, false, None)
                    };
                    let projected = match &argument {
                        NestedIntegerArgument::Projected(projection) => Some(projection.caller_axis),
                        _ => None,
                    };
                    match handle(calls, expression, signature, argument, &ScalarType::Unit)? {
                        ActualCallResult::Unit => {}
                        ActualCallResult::EmptyUnit if COLLECT => path = IntegerInputs::default(),
                        ActualCallResult::ProjectedUnit(survivors) if COLLECT => {
                            path.restrict_axis(projected?, &survivors);
                        }
                        _ => return None,
                    }
                } else {
                    let (condition, then_block, else_block) = match calls.conditionals.get(&expression)? {
                        ConditionalRegion::Unit { condition, then_block, .. } =>
                            (condition, *then_block, None),
                        ConditionalRegion::Value { condition, then_block, else_block, .. }
                            if structure.checked_types.expressions.get(&expression) == Some(&ScalarType::Unit) =>
                            (condition, *then_block, Some(*else_block)),
                        _ => return None,
                    };
                    #[cfg(feature = "internal-checker")]
                    let observed_call_guard = evaluated_guard.0.is_some()
                        && structure.checker_ordinary_call_guards.contains_key(condition);
                    #[cfg(feature = "internal-checker")]
                    let exact_compound = path.exact_startup_compound_branch(calls,*condition,roots)?;
                    #[cfg(feature = "internal-checker")]
                    let compound_recorded = exact_compound.is_some();
                    #[cfg(feature = "internal-checker")]
                    let ordinary = {
                        let comparison = if exact_compound.is_some() { exact_compound }
                        else if let Some(projected) = path.observed_boolean_guard(calls, *condition, roots)? {
                            Some(projected)
                        } else if let Some(projected) = path.observed_float_guard(calls, *condition, roots)? {
                            Some(projected)
                        } else if let Some(compound) = path.callable_compound_branch(calls, *condition, roots, [true, true])? {
                            Some(compound)
                        } else if evaluated_guard.0.is_some() {
                            evaluated_guard.0
                        } else if authored_return.prefer_legacy_root_compound(calls, block, *condition, roots) {
                            None
                        } else {
                            path.ordinary_predicate_at(structure, *condition, roots, [true, true])?
                        };
                        if comparison.is_none()
                            && !matches!(structure.checker_branches.get(condition), Some(CheckerPredicate::Boolean(_)))
                        {
                            path.charge_local_alias_work(&mut roots.ordinary_local_work, 4)?;
                        }
                        comparison
                    };
                    #[cfg(not(feature = "internal-checker"))]
                    let ordinary: Option<[IntegerInputs; 2]> = None;
                    let keep_arm_rows = ordinary.is_some();
                    let (yes, no, axis) = if let Some([no, yes]) = ordinary {
                        (yes, no, None)
                    } else if let Some(predicate) = structure.checker_branches.get(condition) {
                        path.split(roots, predicate)?
                    } else {
                        #[cfg(feature = "internal-checker")]
                        {
                            authored_return.split_unprepared(calls, RootBranchSlot {
                                block, item: item.position, parent: expression, condition: *condition, output: None,
                            }, roots, path)?
                        }
                        #[cfg(not(feature = "internal-checker"))]
                        return None;
                    };
                    #[cfg(feature = "internal-checker")]
                    if let Some((source, trace)) = &roots.startup_trace {
                        // The same typed comparison already split the exact
                        // row. Admit its source event only if exactly one
                        // successor is reachable; effectful guards still need
                        // their own authenticated execution route.
                        let ordinary_exact_guard = trace.borrow().admits_typed_ordinary_startup()
                            && (matches!(structure.checker_ordinary_booleans.get(condition),
                                Some(super::reference::CheckerOrdinaryBoolean::Binding(_)))
                                || (roots.allow_exact_contextual_bool
                                    && exact_startup_contextual_boolean_atom(structure, *condition))
                                || structure.checker_ordinary_integer_comparisons.contains_key(condition)
                                || observed_call_guard || compound_recorded);
                        if evaluated_guard.1.is_some()
                            || !(ordinary_exact_guard || matches!(structure.checker_branches.get(condition),
                                Some(CheckerPredicate::Boolean(_) | CheckerPredicate::Integer(_))))
                            || yes.is_unreachable() == no.is_unreachable()
                        { return None; }
                        let at = calls.occurrences.get(condition.0)?.span;
                        trace.try_borrow_mut().ok()?.branch(wosy_syntax::SourceSpan::new((*source).clone(), at), !yes.is_unreachable())?;
                    }
                    #[cfg(feature = "internal-checker")]
                    let (yes, no, keep_arm_rows) = if let Some(histories) = roots.callable_history {
                        let mut yes = yes;
                        let mut no = no;
                        let at = calls.occurrences.get(condition.0)?.span;
                        let mut histories = histories.borrow_mut();
                        histories.append_rows(&mut yes, at, true)?;
                        histories.append_rows(&mut no, at, false)?;
                        (yes, no, true)
                    } else { (yes, no, keep_arm_rows) };
                    let (arm, incoming, alternate) = if yes.is_unreachable() {
                        let Some(else_block) = else_block.filter(|_| !no.is_unreachable()) else {
                            path = no;
                            continue;
                        };
                        (else_block, no, None)
                    } else {
                        (then_block, yes, (!no.is_unreachable()).then_some((else_block, no)))
                    };
                    branches.push(IntegerBranchFrame {
                        #[cfg(feature = "internal-checker")]
                        value_assignment: None,
                        block, next, depth, axis, keep_arm_rows, alternate, first: None,
                    });
                    block = arm;
                    next = 0;
                    depth = roots.axes.len();
                    path = incoming;
                }
            }
            BlockItemKind::FinalOutput(slot) => {
                #[cfg(feature = "internal-checker")]
                if branches.last().is_some_and(|frame| frame.value_assignment.is_some()) {
                    let mut frame = branches.pop()?;
                    let mut write = frame.value_assignment.take()?;
                    if !SUSPEND_CALL || block != write.arm || slot.output != 0 || region.final_outputs().nth(1).is_some()
                        || structure.edges.get(&(OccurrenceParent::Block(block), OccurrenceEdge::FinalOutput {
                            item: slot.item, output: 0,
                        })) != Some(&OccurrenceNode::Expression(slot.expression))
                    {
                        return None;
                    }
                    let (axis, _) = write.pending.next()?;
                    let &(_, ty) = roots.axes.get(axis)?;
                    if structure.checked_types.expressions.get(&slot.expression) != Some(ty) {
                        return None;
                    }
                    let [row] = path.0.as_slice() else { return None; };
                    if row.affine.is_some() || row.entry.is_some() { return None; }
                    if matches!(calls.conditionals.get(&slot.expression), Some(ConditionalRegion::Value { .. })) {
                        let (arm, condition, chosen) = exact_conditional_value_arm(calls, roots, row, slot.expression)?;
                        trace_exact_value_arm(calls, roots, condition, chosen)?;
                        write.arm = arm;
                        frame.value_assignment = Some(write);
                        branches.push(frame);
                        block = arm;
                        next = 0;
                        depth = roots.axes.len();
                        continue;
                    }
                    let value = exact_returning_local_write_value(calls, roots, row, slot.expression, ty)?;
                    write.pending.evaluated.push((axis, value));
                    path.drop_locals(write.scope_depth);
                    roots.truncate(write.scope_depth);
                    match resume_exact_assignment(calls, roots, write.pending, path, frame.block, frame.next,
                        frame.depth, branches, terminal, guard)? {
                        ExactAssignmentResume::Live(cursor_state) => {
                            IntegerBlockCursor { block, next, depth, path, branches, terminal, guard, .. } = cursor_state;
                        }
                        ExactAssignmentResume::Suspended(cursor_state, effect) => {
                            *cursor = cursor_state;
                            return Some(IntegerControl::PendingCall(effect));
                        }
                    }
                    continue;
                }
                #[cfg(feature = "internal-checker")]
                let grouped_terminal = Authored::OBSERVE_GROUPED_TERMINAL_SPLIT
                    && grouped_terminal_split(calls, block, slot).is_some();
                #[cfg(not(feature = "internal-checker"))]
                let grouped_terminal = false;
                #[cfg(feature = "internal-checker")]
                if Authored::OBSERVE_RESULT_PAIR && !grouped_terminal {
                    authored_return.observe_result_pair(calls, block, slot, roots, &path)?;
                    // This arm has returned, but its sibling can still have
                    // ordinary calls to execute before publishing its group.
                    if suspend_terminal {
                        if !branches.is_empty() {return None;}
                        if let Some((arm,incoming,arm_depth))=terminal.pop() {
                            roots.truncate(arm_depth);
                            block=arm; next=0; depth=arm_depth; path=incoming;
                            continue;
                        }
                    }
                    roots.truncate(depth);
                    return Some(IntegerControl::Returned);
                }
                let ty = structure.checked_types.expressions.get(&slot.expression)?;
                if let Some(expected) = tail {
                    #[cfg(feature = "internal-checker")]
                    let array = Authored::OBSERVE_FIXED_ARRAY && matches!(ty, ScalarType::Array { .. })
                        && matches!(expected, ScalarType::Array { .. }) && super::scalar_type_equal(ty, expected);
                    #[cfg(not(feature = "internal-checker"))]
                    let array = false;
                    if slot.output != 0 || (ty != expected && !array) {
                        return None;
                    }
                } else if !grouped_terminal && !is_integer_type(ty) {
                    return None;
                }
                if let Some(ConditionalRegion::Value { condition, then_block, else_block, .. }) =
                    calls.conditionals.get(&slot.expression)
                {
                    let expected = if grouped_terminal { None } else { Some(tail?) };
                    #[cfg(feature = "internal-checker")]
                    let selected = match expected {
                        Some(expected) if !SUSPEND_CALL && returns.is_none() && authored_return.discards_closed_float_output() =>
                            [*else_block, *then_block].map(|arm| !closed_literal_float_arm(structure, arm, expected)),
                        _ => [true, true],
                    };
                    #[cfg(feature = "internal-checker")]
                    let exact_compound = path.exact_startup_compound_branch(calls,*condition,roots)?;
                    #[cfg(feature = "internal-checker")]
                    let compound_recorded = exact_compound.is_some();
                    #[cfg(feature = "internal-checker")]
                    let ordinary = {
                        let comparison = if exact_compound.is_some() { exact_compound }
                        else if evaluated_guard.0.is_some() {
                            evaluated_guard.0
                        } else if authored_return.prefer_legacy_root_compound(calls, block, *condition, roots) {
                            None
                        } else if authored_return.discards_closed_float_output() {
                            // Demand only branches that still have work to prove.
                            // Every reached guard operand is still evaluated by
                            // the same checked short-circuit Boolean transfer.
                            match path.callable_compound_branch(calls, *condition, roots, selected)? {
                                Some(rows) => Some(rows),
                                None => path.ordinary_predicate_at(structure, *condition, roots, selected)?,
                            }
                        } else {
                            path.ordinary_predicate_at(structure, *condition, roots, [true, true])?
                        };
                        if comparison.is_none()
                            && !matches!(structure.checker_branches.get(condition), Some(CheckerPredicate::Boolean(_)))
                        {
                            path.charge_local_alias_work(&mut roots.ordinary_local_work, 4)?;
                        }
                        comparison
                    };
                    #[cfg(not(feature = "internal-checker"))]
                    let ordinary: Option<[IntegerInputs; 2]> = None;
                    let (yes, no, _) = if let Some([no, yes]) = ordinary {
                        (yes, no, None)
                    } else if let Some(predicate) = structure.checker_branches.get(condition) {
                        path.split(roots, predicate)?
                    } else {
                        #[cfg(feature = "internal-checker")]
                        {
                            authored_return.split_unprepared(calls, RootBranchSlot {
                                block, item: slot.item, parent: slot.expression, condition: *condition, output: Some(slot.output),
                            }, roots, path)?
                        }
                        #[cfg(not(feature = "internal-checker"))]
                        return None;
                    };
                    #[cfg(feature = "internal-checker")]
                    if let Some((source, trace)) = &roots.startup_trace {
                        // The same typed comparison already split the exact
                        // row. Admit its source event only if exactly one
                        // successor is reachable; effectful guards still need
                        // their own authenticated execution route.
                        let ordinary_exact_guard = trace.borrow().admits_typed_ordinary_startup()
                            && (matches!(structure.checker_ordinary_booleans.get(condition),
                                Some(super::reference::CheckerOrdinaryBoolean::Binding(_)))
                                || (roots.allow_exact_contextual_bool
                                    && exact_startup_contextual_boolean_atom(structure, *condition))
                                || structure.checker_ordinary_integer_comparisons.contains_key(condition) || compound_recorded);
                        if evaluated_guard.1.is_some()
                            || !(ordinary_exact_guard || matches!(structure.checker_branches.get(condition),
                                Some(CheckerPredicate::Boolean(_) | CheckerPredicate::Integer(_))))
                            || yes.is_unreachable() == no.is_unreachable()
                        { return None; }
                        let at = calls.occurrences.get(condition.0)?.span;
                        trace.try_borrow_mut().ok()?.branch(wosy_syntax::SourceSpan::new((*source).clone(), at), !yes.is_unreachable())?;
                    }
                    #[cfg(feature = "internal-checker")]
                    let (no, yes) = (
                        if selected[0] { no } else { IntegerInputs::default() },
                        if selected[1] { yes } else { IntegerInputs::default() },
                    );
                    #[cfg(feature = "internal-checker")]
                    let (yes, no) = if let Some(histories) = roots.callable_history {
                        let mut yes = yes;
                        let mut no = no;
                        let at = calls.occurrences.get(condition.0)?.span;
                        let mut histories = histories.borrow_mut();
                        histories.append_rows(&mut yes, at, true)?;
                        histories.append_rows(&mut no, at, false)?;
                        (yes, no)
                    } else { (yes, no) };
                    if suspend_terminal {
                        if !branches.is_empty() {
                            return None;
                        }
                        (block, path) = match (yes.is_unreachable(), no.is_unreachable()) {
                            (false, false) => {
                                terminal.push((*else_block, no, roots.axes.len()));
                                (*then_block, yes)
                            }
                            (false, true) => (*then_block, yes),
                            (true, false) => (*else_block, no),
                            _ => return None,
                        };
                        next = 0;
                        continue;
                    }
                    let mut any_returned = false;
                    for (index, (arm, incoming)) in [(*then_block, yes), (*else_block, no)].into_iter().enumerate() {
                        if incoming.is_unreachable() {
                            continue;
                        }
                        let branch_return = if Authored::ENABLED {
                            authored_return.branch(structure, block, slot, index, arm)
                        } else {
                            authored_return
                        };
                        match walk_integer_block::<USE_IMPORTED_BOUND, COLLECT, _>(calls, roots, arm, incoming, expected, returns.as_deref_mut(), handle_call, failures, imports, branch_return)? {
                            IntegerControl::Returned => { any_returned = true; }
                            failure @ IntegerControl::Fail(_) => return Some(failure),
                            IntegerControl::Continue(outgoing) if COLLECT && outgoing.is_unreachable() => {
                                #[cfg(feature = "internal-checker")]
                                if Authored::REQUIRE_TOTAL_RETURN && !grouped_terminal {
                                    return None;
                                }
                            }
                            IntegerControl::Continue(_) => return None,
                            IntegerControl::PendingCall(_) => return None,
                        }
                    }
                    roots.truncate(depth);
                    return Some(if grouped_terminal && !any_returned {
                        IntegerControl::Continue(IntegerInputs::default())
                    } else {
                        IntegerControl::Returned
                    });
                }
                #[cfg(feature = "internal-checker")]
                if Authored::OBSERVE_FIXED_ARRAY {
                    authored_return.observe_fixed_array(calls, slot, ty, roots, &path)?;
                    if let Some((source, trace)) = &roots.startup_trace {
                        let [_] = path.0.as_slice() else { return None; };
                        trace.try_borrow_mut().ok()?.append(super::checker_project::failure_search::PathStep::Output(
                            wosy_syntax::SourceSpan::new((*source).clone(), slot.span)))?;
                    }
                    roots.truncate(depth);
                    return Some(IntegerControl::Returned);
                }
                #[cfg(feature = "internal-checker")]
                if roots.allow_real_integer_tail_call && COLLECT && SUSPEND_CALL && suspend_integer
                    && structure.checker_direct_targets.contains_key(&slot.expression)
                {
                    // Only the outer symbolic return can discard the child's
                    // exact partition without needing to compose it again.
                    let symbolic_root = discarded_return.as_deref().copied() == Some(false)
                        && block == structure.root && branches.is_empty();
                    if !tail.is_some_and(is_integer_type) || !terminal.is_empty()
                        || (!symbolic_root && !returns.as_ref().is_some_and(|completed| completed.is_empty()))
                    {
                        return None;
                    }
                    let [row] = path.0.as_slice() else { return None; };
                    if row.affine.is_some() || row.entry.is_some() { return None; }
                    charge_call_work(roots.ordinary_local_work.get_or_insert(0), 1)?;
                    *cursor = IntegerBlockCursor { block, next, depth, path, branches, terminal, guard, assignment_call: None };
                    return Some(IntegerControl::PendingCall(ExactCallEffect::TailInteger {
                        call: slot.expression, ty,
                    }));
                }
                #[cfg(feature = "internal-checker")]
                if let Some(target) = computed_returns.as_deref_mut() {
                    if (roots.exact_returning_local_writes || roots.exact_unary_contract_arithmetic)
                        && roots.projected_entry_axis.is_none()
                        && !roots.named_pair_rectangles && roots.independent_product.is_none()
                    {
                        if let Some(recipe) = structure.checker_exact_integer_values.get(&slot.expression) {
                            let work = return_capture_work.as_deref_mut()?;
                            charge_partition_capture(work, &path, roots.axes.len().checked_add(1)?)?;
                            let at = returns.as_ref()?.len();
                            let [row] = path.0.as_slice() else { return None; };
                            if at != 0 || !target.is_empty() { return None; }
                            let value = exact_row_integer_value(calls, roots, row, ty, recipe)?;
                            if let Some((source, trace)) = &roots.startup_trace {
                                trace.try_borrow_mut().ok()?.append(super::checker_project::failure_search::PathStep::Output(
                                    wosy_syntax::SourceSpan::new((*source).clone(), slot.span)))?;
                            }
                            target.push((at, ComputedIntegerReturn::Exact(value)));
                            path = IntegerInputs::default();
                            continue;
                        }
                    } else if let Some((operator, operands)) = structure.checker_integer_final_operations.get(&slot.expression) {
                        let work = return_capture_work.as_deref_mut()?;
                        charge_partition_capture(work, &path, roots.axes.len().checked_add(1)?)?;
                        let at = returns.as_ref()?.len();
                        let operation = AuthoredIntegerOperation::checked(operator)?;
                        let (min, max) = super::typecheck::integer_bounds(ty)?;
                        let axis = |operand| match calls.prepared_plain_name(operand)? {
                            PlainNameIdentity::Lexical(binding) => {
                                let (axis, actual) = roots.lookup(binding)?;
                                (actual == ty).then_some(axis)
                            }
                            _ => None,
                        };
                        let [left, right] = operands.map(|operand| {
                            (structure.checker_integer_literals.get(&operand), axis(operand))
                        });
                        for row in &path.0 {
                            if roots.named_pair_rectangles {
                                row.require_named_pair_entry(roots.named_pair_bool_axis, work)?;
                            }
                            let value = computed_projected_value(row, roots.projected_entry_axis, if roots.independent_product.is_some() { roots.parameters } else { 2 },
                                operation, left, right, &min, &max)?;
                            let piece = if let Some(formal) = roots.projected_entry_axis {
                                ComputedIntegerReturn::Projected(IntegerReturnPartition {
                                    span: slot.span, input: Rc::clone(row.entry_domain(formal)),
                                    output: match value {
                                        ComputedProjectedValue::Singleton(output) => IntegerPartitionOutput::Singleton(output),
                                        ComputedProjectedValue::Identity(_) => IntegerPartitionOutput::InputAlias,
                                        ComputedProjectedValue::Affine(_, transform) => IntegerPartitionOutput::InputAffine(transform),
                                    },
                                }, roots.callable_history.as_ref().map(|_| row.callable_history))
                            } else if roots.independent_product.is_some() {
                                ComputedIntegerReturn::Product(ProductPiece::computed(row, roots.parameters, slot.span, value, work)?)
                            } else {
                                ComputedIntegerReturn::Pair(IntegerPairReturnPartition {
                                    orders:row.formal_orders(2,work)?,
                                    span: slot.span,
                                    anchor: row.projected_from,
                                    inputs: [Rc::clone(&row[0]), Rc::clone(&row[1])],
                                    output: match value {
                                        ComputedProjectedValue::Singleton(output) => IntegerPairPartitionOutput::Singleton(output),
                                        ComputedProjectedValue::Identity(axis) => IntegerPairPartitionOutput::InputAlias(axis),
                                        ComputedProjectedValue::Affine(axis, transform) => IntegerPairPartitionOutput::InputAffine(axis, transform),
                                    },
                                })
                            };
                            target.push((at, piece));
                        }
                        path = IntegerInputs::default();
                        continue;
                    }
                }
                #[cfg(feature = "internal-checker")]
                if authored_return.discards_closed_float_output()
                    && tail == Some(ty) && matches!(ty, ScalarType::F32 | ScalarType::F64)
                {
                    if returns.is_some() || SUSPEND_CALL
                        || structure.edges.get(&(OccurrenceParent::Block(block), OccurrenceEdge::FinalOutput {
                            item: slot.item, output: 0,
                        })) != Some(&OccurrenceNode::Expression(slot.expression))
                    { return None; }
                    if !structure.checker_literal_float_outputs.contains(&slot.expression)
                        && !authored_return.closed_constant_float_output(slot.expression)
                    {
                        if let Some(conversion) = authored_return.closed_unary_effect(slot.expression, ClosedUnaryKind::SignedFloat) {
                            charge_call_work(roots.ordinary_local_work.get_or_insert(0), 12)?;
                            if scalar_call_literal(structure, conversion.argument, &conversion.input, false).is_none() {
                                let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(conversion.argument)?
                                    else { return None; };
                                let (_, ty) = roots.lookup(binding)?;
                                if ty != &conversion.input { return None; }
                            }
                        } else if let Some(readonly) = authored_return.closed_readonly_float_tail(slot.expression) {
                            charge_call_work(roots.ordinary_local_work.get_or_insert(0), 12)?;
                            for (argument, input) in &readonly.arguments {
                                if scalar_call_literal(structure, *argument, input, false).is_none() {
                                    let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(*argument)?
                                        else { return None; };
                                    let (_, ty) = roots.lookup(binding)?;
                                    if ty != input { return None; }
                                }
                            }
                        } else if !authored_return.closed_scalar_float_read(slot.expression) {
                            let read = authored_return.closed_fixed_float_read(slot.expression)?;
                            charge_call_work(roots.ordinary_local_work.get_or_insert(0), 13)?;
                            for (index, extent) in read.axes {
                                let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(index)? else { return None; };
                                let (axis, ty) = roots.lookup(binding)?;
                                if *ty != ScalarType::U64 { return None; }
                                let work = roots.ordinary_local_work.get_or_insert(0);
                                let extent = BigInt::from(extent);
                                for row in &path.0 {
                                    charge_call_work(work, 1)?;
                                    let (minimum, maximum) = row.get(axis)?.extremes()?;
                                    if minimum.sign() == num_bigint::Sign::Minus || maximum >= &extent { return None; }
                                }
                            }
                        }
                    }
                    roots.truncate(depth);
                    return Some(IntegerControl::Returned);
                }
                #[cfg(feature = "internal-checker")]
                if COLLECT && SUSPEND_CALL && roots.independent_product.is_some()
                    && tail==Some(&ScalarType::Bool) && ty==&ScalarType::Bool
                    && plain_typed_return(calls,&slot,ty,roots).is_none()
                {
                    static FALSE:std::sync::LazyLock<BigInt>=std::sync::LazyLock::new(||0.into());
                    static TRUE:std::sync::LazyLock<BigInt>=std::sync::LazyLock::new(||1.into());
                    let (no,yes)=if let Some(predicate)=structure.checker_simple_bool_values.get(&slot.expression) {
                        let (yes,no,_)=std::mem::take(&mut path).split(roots,predicate)?;
                        (no,yes)
                    }else{
                        let [no,yes]=path.ordinary_predicate_at(structure,slot.expression,roots,[true,true])??;
                        (no,yes)
                    };
                    let records=returns.as_deref_mut()?;
                    for (state,value) in [(no,&*FALSE),(yes,&*TRUE)] {
                        if state.is_unreachable(){continue;}
                        let work=return_capture_work.as_deref_mut()?;
                        charge_partition_capture(work,&state,roots.axes.len())?;
                        records.push(IntegerReturningPath{span:slot.span,value:IntegerReturn::Const(value),ty,state,
                            axes:roots.axes.iter().map(|(binding,_)|*binding).collect()});
                    }
                    path=IntegerInputs::default();
                    continue;
                }
                #[cfg(feature = "internal-checker")]
                let exact_boolean = if COLLECT && SUSPEND_CALL && tail == Some(&ScalarType::Bool)
                    && ty == &ScalarType::Bool && path.0.len() == 1
                    && (structure.checker_ordinary_booleans.contains_key(&slot.expression)
                        || structure.checker_ordinary_integer_comparisons.contains_key(&slot.expression)
                        || structure.checker_simple_bool_values.contains_key(&slot.expression))
                    && plain_typed_return(calls, &slot, ty, roots).is_none()
                {
                    // Evaluate the original typed terminal expression on the
                    // current row. A split without a unique Boolean answer
                    // cannot be represented as a concrete return.
                    static FALSE: std::sync::LazyLock<BigInt> = std::sync::LazyLock::new(|| BigInt::from(0u8));
                    static TRUE: std::sync::LazyLock<BigInt> = std::sync::LazyLock::new(|| BigInt::from(1u8));
                    let (no, yes) = if let Some(predicate) = structure.checker_simple_bool_values.get(&slot.expression) {
                        let (yes, no, _) = std::mem::take(&mut path).split(roots, predicate)?;
                        (no, yes)
                    } else {
                        let [no, yes] = path.ordinary_predicate_at(structure, slot.expression, roots, [true, true])??;
                        (no, yes)
                    };
                    match (no.is_unreachable(), yes.is_unreachable()) {
                        (false, true) => { path = no; Some(IntegerReturn::Const(&FALSE)) }
                        (true, false) => { path = yes; Some(IntegerReturn::Const(&TRUE)) }
                        _ => return None,
                    }
                } else {
                    None
                };
                #[cfg(not(feature = "internal-checker"))]
                let exact_boolean = None;
                #[cfg(feature = "internal-checker")]
                if let Some(complete)=discarded_return.as_deref_mut().filter(|_| is_integer_type(ty)) {
                    if let Some((operator,[left,right]))=structure.checker_integer_final_operations.get(&slot.expression) {
                        let checked_operand=|operand:&OccurrenceOrdinal| {
                            if structure.checked_types.expressions.get(operand)!=Some(ty)
                                || structure.checker_contextual_occurrences.contains(operand) {return None;}
                            if let Some(value)=structure.checker_integer_literals.get(operand) {
                                return Some((Some(value),None));
                            }
                            let PlainNameIdentity::Lexical(binding)=calls.prepared_plain_name(*operand)? else {return None;};
                            let (axis,actual)=roots.lookup(binding)?;
                            (actual==ty).then_some((None,Some(axis)))
                        };
                        let operands=[checked_operand(left)?,checked_operand(right)?];
                        let operation=AuthoredIntegerOperation::checked(operator)?;
                        let (min,max)=super::typecheck::integer_bounds(ty)?;
                        let work=roots.ordinary_local_work.get_or_insert(0);
                        for row in &path.0 {
                            charge_call_work(work,row.len().saturating_add(1))?;
                            compute_row_integer_operation(row,operation,operands[0],operands[1],&min,&max)?;
                        }
                        *complete=true;
                        roots.truncate(depth);
                        return Some(IntegerControl::Returned);
                    }
                }
                let value = if let Some(value) = plain_typed_return(calls, &slot, ty, roots).or(exact_boolean) {
                    value
                } else if Authored::ENABLED && tail.is_some() {
                    IntegerReturn::Const(authored_return.at(calls, block, slot, ty, roots, &path)?)
                } else {
                    return None;
                };
                if tail.is_some() {
                    #[cfg(feature = "internal-checker")]
                    if let Some((source, trace)) = &roots.startup_trace {
                        let [_] = path.0.as_slice() else { return None; };
                        trace.try_borrow_mut().ok()?.append(super::checker_project::failure_search::PathStep::Output(
                            wosy_syntax::SourceSpan::new((*source).clone(), slot.span)))?;
                    }
                    if let Some(complete) = discarded_return.as_deref_mut() { *complete = true; }
                    #[cfg(feature = "internal-checker")]
                    if Authored::OBSERVE_RETURN {
                        authored_return.observe_return(slot, value, roots, &path)?;
                    }
                    if let Some(returns) = returns.as_deref_mut() {
                        if let Some(work) = return_capture_work.as_deref_mut() {
                            charge_partition_capture(work, &path, roots.axes.len())?;
                        }
                        returns.push(IntegerReturningPath {
                            span: slot.span,
                            value,
                            ty,
                            state: path,
                            axes: roots.axes.iter().map(|(binding, _)| *binding).collect(),
                        });
                    }
                    if SUSPEND_CALL {
                        path = IntegerInputs::default();
                        continue;
                    }
                    roots.truncate(depth);
                    return Some(IntegerControl::Returned);
                }
            }
            BlockItemKind::Assignment { group } => {
                #[cfg(feature = "internal-checker")]
                if let Some(group) = structure.checker_integer_call_groups.get(&(group.block, group.item))
                    .filter(|group| group.assignment)
                {
                    let (first, ty) = group.bindings.first()?;
                    if !roots.park_history_call(group.call)
                        && !(SUSPEND_CALL && suspend_integer && roots.allow_ordinary_integer_locals)
                    { return None; }
                    *cursor = IntegerBlockCursor { block, next, depth, path, branches, terminal,
                        guard, assignment_call: None };
                    return Some(IntegerControl::PendingCall(ExactCallEffect::Scalar {
                        call: group.call, binding: Some(first), ty,
                    }));
                }
                if path.0.iter().any(IntegerRow::has_joint_orders) {
                    #[cfg(feature = "internal-checker")]
                    if let Some((binding,ty,rhs,destination))=checked_scalar_assignment(calls,group) {
                        if !structure.checker_contextual_occurrences.contains(&destination)
                            && is_integer_type(ty)
                        {
                            if let Some(literal)=structure.checker_integer_literals.get(&rhs) {
                                let (axis,actual)=roots.lookup(binding)?;
                                if actual!=ty || !super::typecheck::integer_literal_fits_type(literal,ty)
                                    || roots.projected_entry_axis.is_some()
                                {return None;}
                                let assigned=Rc::new(IntegerSet::singleton(literal));
                                let work=roots.ordinary_local_work.get_or_insert(0);
                                path.overwrite_affine(axis,&assigned,false,work)?;
                                continue;
                            }
                        }
                    }
                    // An unmodeled write must not turn the old targeted
                    // relation into a fact about a new value in its slot.
                    return None;
                }
                #[cfg(feature = "internal-checker")]
                if roots.callable_history.is_some() {
                    if let Some((binding, at)) = observed_local_float_write(calls, group) {
                        for row in &mut path.0 {
                            let value = evaluate_current_float(calls, at, roots, row)?;
                            row.replace_observed_float(binding, value)?;
                        }
                        continue;
                    }
                    if let Some(write) = observed_float_struct_write(calls, group) {
                        for row in &mut path.0 {
                            if !row.storage.as_ref()?.has_observed_aggregate(write.declaration) { return None; }
                            roots.callable_history?.borrow().charge(write.fields.len())?;
                            // Evaluate every source field in order before publishing any
                            // destination cell, so a later RHS may read the old object.
                            let values = write.fields.iter().map(|(field, at)| {
                                Some((field.index, evaluate_current_float(calls, *at, roots, row)?))
                            }).collect::<Option<Vec<_>>>()?;
                            let storage = Rc::make_mut(row.storage.as_mut()?);
                            for (field, value) in values {
                                storage.overwrite_observed_field(FloatFieldCell { declaration: write.declaration.clone(),
                                    indices: NominalFieldIndices::None, structure: write.structure.clone(), field }, value)?;
                            }
                        }
                        continue;
                    }
                    if let Some((target,value)) = observed_f32_array::assignment(calls,group) {
                        for row in &mut path.0 {
                            let value = evaluate_current_float(calls,value,roots,row)?;
                            let destination = target.address(calls,roots,row)?;
                            Rc::make_mut(row.storage.as_mut()?).overwrite_f32_array_element(destination,value)?;
                        }
                        continue;
                    }
                    if let Some((target, value)) = observed_float_write(calls, group) {
                        let read = roots.observed_float_field_read?;
                        for row in &mut path.0 {
                            roots.callable_history?.borrow().charge(1)?;
                            let destination = target.cell(roots, row)?;
                            let storage = row.storage.as_ref()?;
                            let assigned = match &value {
                                ObservedFloatRhs::Literal(value) => *value,
                                ObservedFloatRhs::Field(place) => read(storage, &place.cell(roots, row)?)?,
                                ObservedFloatRhs::Expression(at) => evaluate_current_float(calls, *at, roots, row)?,
                            };
                            Rc::make_mut(row.storage.as_mut()?).overwrite_observed_field(destination, assigned)?;
                        }
                        continue;
                    }
                    if let Some(write) = projected_integer_storage_write(calls, group) {
                        for row in &mut path.0 {
                            write.apply(Rc::make_mut(row.storage.as_mut()?))?;
                        }
                        continue;
                    }
                    if roots.observed_float_field_read.is_some() {
                        if let Some(write) = observed_integer::write(calls, group) {
                            for row in &mut path.0 { write.apply(calls, roots, row)?; }
                            continue;
                        }
                    }
                }
                #[cfg(feature = "internal-checker")]
                if roots.allow_extended_scalar_locals && roots.allow_ordinary_contextual_places
                    && matches!(calls.boundary.results.as_slice(), [result] if result.ty == ScalarType::Unit)
                {
                    if let Some(update) = structure.checker_contextual_counter_updates.get(&(group.block, group.item)) {
                        let (binding, ty, rhs, destination) = checked_scalar_assignment(calls, group)?;
                        let (axis, active_ty) = roots.lookup(binding)?;
                        if active_ty != ty || !is_integer_type(ty) || update.rhs != rhs
                            || !structure.checker_contextual_occurrences.contains(&destination)
                        {
                            return None;
                        }
                        use super::reference::CheckerContextualCounterOperand::{Lexical, Literal};
                        let exact;
                        let amount = match &update.amount {
                            Literal(value) => value,
                            Lexical(binding) => {
                                if roots.closed_additive_guards {
                                    let (argument,actual_ty)=roots.lookup(binding)?;
                                    if actual_ty!=ty || argument==axis {return None;}
                                    let operation=AuthoredIntegerOperation::checked(&update.operator)?;
                                    let (min,max)=super::typecheck::integer_bounds(ty)?;
                                    let work=roots.ordinary_local_work.get_or_insert(0);
                                    for row in &mut path.0 {
                                        row.write_contextual_lexical_amount(axis,argument,operation,&min,&max,work)?;
                                    }
                                    continue;
                                }
                                if roots.symbolic_context_entry_amount {
                                    let (argument, actual_ty) = roots.lookup(binding)?;
                                    if actual_ty != ty || argument == axis { return None; }
                                    let operation = AuthoredIntegerOperation::checked(&update.operator)?;
                                    let (min, max) = super::typecheck::integer_bounds(ty)?;
                                    let work = roots.symbolic_context_work.as_mut()?;
                                    for row in &mut path.0 {
                                        if row.affine.is_some() || row.entry.is_some() { return None; }
                                        charge_call_work(work, row.len().saturating_add(row.equal_axes().len()).saturating_add(5))?;
                                        let amount = row.get(argument)?.singleton_value()?;
                                        if amount.bits() == 0 {
                                            // The prepared ordinary Add/Subtract by
                                            // zero leaves the exact place unchanged.
                                            continue;
                                        }
                                        let entry = row.get(axis)?.singleton_value()?;
                                        let exit = operation.apply(Cow::Borrowed(entry), Cow::Borrowed(amount), &min, &max)?;
                                        if exit < min || exit > max { return None; }
                                        row.overwrite(axis, Rc::new(IntegerSet::singleton(&exit)), false);
                                    }
                                    continue;
                                }
                                // One original checked actual row only. Do not
                                // project a symbolic operand independently of
                                // its contextual entry or reuse across calls.
                                if !SUSPEND_CALL || !roots.allow_exact_contextual_counter_argument { return None; }
                                let (binding_axis, binding_ty) = roots.lookup(binding)?;
                                let [row] = path.0.as_slice() else { return None; };
                                if binding_ty != ty || binding_axis == axis { return None; }
                                charge_call_work(roots.ordinary_local_work.get_or_insert(0), 1)?;
                                exact = row.get(binding_axis)?.singleton_value()?.clone();
                                &exact
                            }
                        };
                        path = path.overwrite_contextual_counter(
                            AuthoredIntegerOperation::checked(&update.operator)?, axis, amount, ty,
                            roots.ordinary_local_work.get_or_insert(0),
                        )?;
                        if path.0.iter().any(|row| row.affine.is_some()) {
                            roots.affine_work.get_or_insert(0);
                        }
                        continue;
                    }
                }
                #[cfg(feature = "internal-checker")]
                if roots.allow_symbolic_contextual_bool {
                    if let Some((binding, ScalarType::Bool, rhs, destination)) = checked_scalar_assignment(calls, group) {
                        if structure.checker_contextual_occurrences.contains(&destination) {
                            let (axis, ty) = roots.lookup(binding)?;
                            if *ty != ScalarType::Bool { return None; }
                            let operand = contextual_boolean_source(calls, roots, rhs)?;
                            let width = roots.axes.len();
                            let work = roots.ordinary_local_work.get_or_insert(0);
                            charge_call_work(work, width.saturating_add(1))?;
                            let mut changes = std::iter::repeat_with(|| None).take(width).collect::<Vec<_>>();
                            changes[axis] = Some(operand);
                            path = path.parallel_overwrite(&changes, work)?;
                            continue;
                        }
                    }
                }
                #[cfg(feature = "internal-checker")]
                if roots.allow_exact_contextual_bool {
                    if let Some((binding, ScalarType::Bool, rhs, destination)) = checked_scalar_assignment(calls, group) {
                        if structure.checker_contextual_occurrences.contains(&destination) {
                            let (axis, ty) = roots.lookup(binding)?;
                            if *ty != ScalarType::Bool { return None; }
                            let [row] = path.0.as_mut_slice() else { return None; };
                            if row.affine.is_some() || row.entry.is_some() { return None; }
                            bool_result_lane(row.get(axis)?.singleton_value()?)?;
                            charge_call_work(roots.ordinary_local_work.get_or_insert(0),
                                4usize.saturating_add(row.equal_axes().len().saturating_mul(3)))?;
                            let value = exact_contextual_boolean_value(calls, roots, row, rhs)?;
                            row.overwrite(axis, value, false);
                            continue;
                        }
                    }
                }
                #[cfg(feature = "internal-checker")]
                if COLLECT && !USE_IMPORTED_BOUND && roots.parallel_value_arm == Some(group.block) {
                    let (binding, ty, rhs) = scalar_value_arm_assignment(calls, group)?;
                    if let Some(value) = calls.structure.checker_integer_literals.get(&rhs) {
                        let (destination, actual) = roots.lookup(binding)?;
                        if actual != ty || destination < roots.parameters { return None; }
                        let work = roots.ordinary_local_work.get_or_insert(0);
                        let width = roots.axes.len();
                        charge_call_work(work, width.saturating_add(1))?;
                        let mut changes = vec![None; width];
                        changes[destination] = Some(ParallelScalarSource::Literal(Rc::new(IntegerSet::singleton(value))));
                        path = path.parallel_overwrite(&changes, work)?;
                    } else {
                        let write = projected_scalar_local_write(calls, group)?;
                        path = apply_projected_scalar_local_write(calls, roots, path, write)?;
                    }
                    continue;
                }
                #[cfg(feature = "internal-checker")]
                if roots.projected_scalar_local_write {
                    if let Some(write) = projected_scalar_local_write(calls, group) {
                        path = apply_projected_scalar_local_write(calls, roots, path, write)?;
                        continue;
                    }
                }
                #[cfg(feature = "internal-checker")]
                if roots.exact_returning_local_writes {
                    // Stage every output without changing its destinations. A
                    // value arm runs in the original ordered block cursor and
                    // joins this same pending assignment when it emits a value.
                    let pending = ExactLexicalAssignment::new(calls, roots, group, &path)?;
                    if !SUSPEND_CALL { return None; }
                    match resume_exact_assignment(calls, roots, pending, path, block, next, depth, branches, terminal, guard)? {
                        ExactAssignmentResume::Live(cursor_state) => {
                            IntegerBlockCursor { block, next, depth, path, branches, terminal, guard, .. } = cursor_state;
                        }
                        ExactAssignmentResume::Suspended(cursor_state, effect) => {
                            *cursor = cursor_state;
                            return Some(IntegerControl::PendingCall(effect));
                        }
                    }
                    continue;
                }
                #[cfg(feature = "internal-checker")]
                if calls.assignments.get(&(group.block, group.item))?.destinations().len() > 1 {
                    if !COLLECT || USE_IMPORTED_BOUND { return None; }
                    if roots.callable_history.is_some_and(|tracker| tracker.borrow().shared)
                        || (SUSPEND_CALL && suspend_integer)
                    {
                        if let Some(mut pending) = parallel_assignment_call(calls, roots, group) {
                            if let Some(histories) = roots.callable_history.filter(|tracker| tracker.borrow().shared) {
                                let stage = match roots.ready_history_call {
                                    Some(site) => pending.calls.iter().position(|(call, _)| *call == site)?,
                                    None => 0,
                                };
                                let &(call, destination) = pending.calls.get(stage)?;
                                let &(binding, ty) = roots.axes.get(destination)?;
                                let width = roots.axes.len();
                                if path.0.iter().any(|row| Some(row.len()) != width.checked_add(stage)) {
                                    return None;
                                }
                                if roots.park_history_call(call) {
                                    *cursor = IntegerBlockCursor { block, next, depth, path, branches, terminal,
                                        guard, assignment_call: None };
                                    return Some(IntegerControl::PendingCall(ExactCallEffect::Scalar {
                                        call, binding: Some(binding), ty,
                                    }));
                                }
                                let handle = handle_call.as_mut()?;
                                let signature = calls.checked_call_signatures.get(&call)?;
                                let span = calls.occurrences.get(call.0)?.span;
                                let mut survivors = IntegerInputs::default();
                                for mut row in std::mem::take(&mut path.0) {
                                    {
                                        let mut tracker = histories.borrow_mut();
                                        tracker.charge(row.len().saturating_add(3))?;
                                        let boundary = tracker.boundary(span, false);
                                        tracker.append(&mut row, boundary);
                                    }
                                    let exact = IntegerInputs(vec![row]);
                                    let argument = actual_nested_argument(calls, call, roots, &exact, true, false, None);
                                    let operands = argument.callable_history_operands(false)?;
                                    let result = handle(calls, call, signature, argument, ty)?;
                                    append_unary_history_return(histories, &exact, operands, result, ty, span,
                                        roots, &mut survivors)?;
                                }
                                if survivors.is_unreachable() {
                                    path = survivors;
                                    continue;
                                }
                                let count = stage.checked_add(1)?;
                                if let Some(&(call, destination)) = pending.calls.get(count) {
                                    let &(binding, ty) = roots.axes.get(destination)?;
                                    *cursor = IntegerBlockCursor { block, next, depth, path: survivors,
                                        branches, terminal, guard, assignment_call: None };
                                    return Some(IntegerControl::PendingCall(ExactCallEffect::Scalar {
                                        call, binding: Some(binding), ty,
                                    }));
                                }
                                for (offset, (_, axis)) in pending.calls.into_iter().enumerate() {
                                    pending.changes[axis] = Some(ParallelScalarSource::Copy(width.checked_add(offset)?));
                                }
                                let work = roots.ordinary_local_work.get_or_insert(0);
                                path = survivors.parallel_overwrite_with_temporary(&pending.changes, count, work)?;
                                continue;
                            }
                            let &(call, destination) = pending.calls.first()?;
                            let &(binding, ty) = roots.axes.get(destination)?;
                            *cursor = IntegerBlockCursor { block, next, depth, path, branches, terminal,
                                guard, assignment_call: Some(PendingAssignmentCall::Parallel(pending)) };
                            return Some(IntegerControl::PendingCall(ExactCallEffect::Scalar {
                                call, binding: Some(binding), ty,
                            }));
                        }
                    }
                    path = ordinary_parallel_assignment(calls, roots, group, path, failures)?;
                    continue;
                }
                let allow_contextual_local_transfers = || COLLECT && !USE_IMPORTED_BOUND
                    && failures.as_deref().is_some_and(|failure| failure.allow_contextual_local_transfers);
                let (axis, value, rhs, destination) = integer_assignment(calls, roots, group, &path, allow_contextual_local_transfers)?;
                #[cfg(not(feature = "internal-checker"))]
                let _ = (rhs, destination);
                let preserve_entry = roots.projected_entry_axis == Some(axis);
                #[cfg(feature = "internal-checker")]
                if SUSPEND_CALL && !USE_IMPORTED_BOUND && roots.projected_entry_axis.is_none()
                    && matches!(calls.boundary.results.as_slice(), [result] if result.ty == ScalarType::Unit)
                    && axis < roots.parameters
                    && checked_exact_unit_formal_literal_write(calls, roots, &path, axis, rhs, destination)?
                {
                    // These equal axes describe copies of the pre-write scalar,
                    // not borrowed storage. Keep both the copies and affine
                    // views anchored to that old value after the formal changes.
                    path.overwrite_affine(axis, &value, false, roots.ordinary_local_work.get_or_insert(0))?;
                    continue;
                }
                if let Some(work) = &mut roots.affine_work {
                    if path.0.iter().any(|row| row.affine_touches(axis)) {
                        #[cfg(feature = "internal-checker")]
                        {
                            if !roots.allow_ordinary_affine_overwrites
                                || (axis < roots.parameters && roots.unit_pair_work.is_some())
                                || !structure.checker_integer_literals.contains_key(&rhs)
                                || (structure.checker_contextual_occurrences.contains(&destination)
                                    && !roots.allow_ordinary_contextual_places)
                            {
                                return None;
                            }
                            path.overwrite_affine(axis, &value, preserve_entry, work)?;
                            continue;
                        }
                        #[cfg(not(feature = "internal-checker"))]
                        { let _ = work; return None; }
                    }
                }
                #[cfg(feature = "internal-checker")]
                if roots.grouped_entry_axes.as_ref().and_then(|axes| axes.get(axis)).is_some_and(|&entry| entry!=axis)
                    && structure.checker_integer_literals.contains_key(&rhs)
                    && !structure.checker_contextual_occurrences.contains(&destination)
                {
                    // The hidden input and any authored copies refer to the
                    // pre-write value; detach the formal without changing them.
                    path.overwrite_affine(axis,&value,false,roots.ordinary_local_work.get_or_insert(0))?;
                    continue;
                }
                if axis < roots.parameters && !preserve_entry {
                    #[cfg(feature = "internal-checker")]
                    let has_blocking_alias = if structure.checker_selected_snapshots.is_empty()
                        && !(super::checker_project::closed_array_extent_history(calls)
                            && roots.axes.iter().any(|(binding,_)|
                                matches!(binding.kind, super::ReferenceBindingKind::CheckerSnapshotField(_))))
                    {
                        path.axis_has_alias(axis)
                    } else {
                        // Hidden aliases preserve a construction-time capture,
                        // not a second authored view of the input formal.
                        path.axis_has_visible_alias(axis, roots)?
                    };
                    #[cfg(not(feature = "internal-checker"))]
                    let has_blocking_alias = path.axis_has_alias(axis);
                    if has_blocking_alias { return None; }
                }
                #[cfg(feature = "internal-checker")]
                path.charge_local_alias_work(&mut roots.ordinary_local_work, 2)?;
                path = path.overwrite(axis, value, preserve_entry);
            }
            BlockItemKind::Binding(ref binding) => {
                #[cfg(feature = "internal-checker")]
                if let Some((owner, length)) = structure.checker_runtime_array_lengths.get(&(block, item.position)) {
                    use super::reference::PlainNameIdentity;
                    let literal = structure.checker_integer_literals.get(length)
                        .map(|value| Rc::new(IntegerSet::singleton(value)));
                    let mut lexical = match calls.prepared_plain_name(*length) {
                        Some(PlainNameIdentity::Lexical(binding)) => {
                            let (axis, ty) = roots.lookup(binding)?;
                            if *ty != ScalarType::U64 { return None; }
                            Some(axis)
                        }
                        _ => None,
                    };
                    let immutable_extent = calls.assignments.is_empty()
                        && (super::checker_project::closed_grouped_array_extent_history(calls)
                            || calls.call_occurrences.iter().all(|site| calls.array_extent_operand(site.ordinal).is_some()));
                    let capture_extent = !calls.assignments.is_empty()
                        && super::checker_project::closed_array_extent_history(calls);
                    let mut computed = None;
                    if let Some(CheckerIntegerCallArgument::AffineLexical { source, steps }) =
                        structure.checker_runtime_array_affine_lengths.get(length)
                    {
                        if !immutable_extent && !capture_extent { return None; }
                        let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(*source)? else { return None; };
                        let (axis,ty) = roots.lookup(binding)?;
                        if *ty != ScalarType::U64 { return None; }
                        let (min,max) = super::typecheck::integer_bounds(ty)?;
                        let steps = steps.iter().map(|(reflected,offset)| IntegerAffineTransform::unit(*reflected,offset.clone()))
                            .collect::<Vec<_>>();
                        let mut composed = IntegerAffineTransform::unit(false,BigInt::from(0));
                        for step in &steps { composed = step.compose(&composed); }
                        let work = roots.ordinary_local_work.get_or_insert(0);
                        for row in &path.0 {
                            let mut values = Cow::Borrowed(row.get(axis)?.as_ref());
                            for step in &steps {
                                step.fits(&values,&min,&max)?;
                                charge_call_work(work,values.interval_count().saturating_add(1))?;
                                values = Cow::Owned(step.apply(&values,false));
                            }
                        }
                        computed = Some(RuntimeArrayExtent::ImmutableAffine(axis,Rc::new(composed)));
                    }
                    let direct_capture=(immutable_extent || capture_extent) && literal.is_none()
                        && lexical.is_none() && computed.is_none();
                    if direct_capture {
                        // The original typed length expression belongs to the
                        // allocation, not to a later query. Keep its checked
                        // result in a hidden immutable lexical coordinate.
                        let program=exact_integer_tree(calls,roots,*length,&ScalarType::U64)?;
                        if program.casts!=0 {return None;}
                        let cell=roots.axes.len();
                        let binding=structure.checker_runtime_array_captures.get(owner)?;
                        path.append_exact_integer_tree(&program,roots.closed_additive_guards,
                            roots.ordinary_local_work.get_or_insert(0))?;
                        roots.add(binding,&ScalarType::U64);
                        if capture_extent {roots.allow_ordinary_affine_overwrites=true;}
                        lexical=Some(cell);
                    }
                    let capture = if capture_extent && !direct_capture && literal.is_none()
                        && (lexical.is_some() || computed.is_some())
                    {
                        Some((roots.axes.len(),structure.checker_runtime_array_captures.get(owner)?))
                    } else { None };
                    for row in &mut path.0 {
                        let mut extent = match (&literal, lexical, &computed) {
                            (Some(value), _, _) => RuntimeArrayExtent::Observed(Rc::clone(value)),
                            (None, Some(axis), None) if immutable_extent || capture_extent => {
                                row.get(axis)?;
                                RuntimeArrayExtent::ImmutableAxis(axis)
                            }
                            (None, Some(axis), None) if row.affine.is_none() && !row.has_closed_radix() => {
                                let value = row.get(axis)?;
                                value.singleton_value()?;
                                RuntimeArrayExtent::Observed(Rc::clone(value))
                            }
                            (None,None,Some(extent)) => extent.clone(),
                            _ => return None,
                        };
                        if let Some((hidden,_)) = capture {
                            // Freeze the allocation's value at the real declaration.
                            // Later scalar writes update the lexical binding, not
                            // this stored alias to its previous value.
                            if row.cells.len()!=hidden { return None; }
                            match &extent {
                                RuntimeArrayExtent::ImmutableAxis(axis) =>
                                    row.append_alias(*axis,Rc::clone(row.get(*axis)?)),
                                RuntimeArrayExtent::ImmutableAffine(axis,transform) => {
                                    let work=roots.ordinary_local_work.get_or_insert(0);
                                    let plan=row.prepare_affine(*axis,row.get(*axis)?,transform,work)?;
                                    row.append_affine(plan);
                                    roots.affine_work.get_or_insert(0);
                                }
                                _=>return None,
                            }
                            extent=RuntimeArrayExtent::ImmutableAxis(hidden);
                        }
                        let extents = row.runtime_array_extents.get_or_insert_with(|| Rc::new(HashMap::new()));
                        if Rc::make_mut(extents).insert(owner.clone(), extent).is_some() { return None; }
                    }
                    if let Some((_,binding))=capture {
                        roots.add(binding,&ScalarType::U64);
                        roots.allow_ordinary_affine_overwrites=true;
                    }
                    continue;
                }
                #[cfg(feature = "internal-checker")]
                if let BindingInitialization::Outputs(outputs) = &binding.initialization {
                    if let Some(extent) = calls.array_extent_operand(outputs.primary) {
                        use super::reference::PreparedArrayExtent;
                        let [receiver] = binding.receivers() else { return None; };
                        if receiver.ty != ScalarType::U64 || !outputs.secondary.is_empty() { return None; }
                        let identity = structure.projected_integer_locals.get(&(block, item.position))?;
                        for row in &mut path.0 {
                            match extent {
                                PreparedArrayExtent::Fixed(value) =>
                                    row.cells.push(Rc::new(IntegerSet::singleton(&BigInt::from(value)))),
                                PreparedArrayExtent::Runtime(owner) => {
                                    match row.runtime_array_extents.as_ref()?.get(owner)? {
                                        RuntimeArrayExtent::Observed(value) => row.cells.push(Rc::clone(value)),
                                        RuntimeArrayExtent::ImmutableAxis(axis) => {
                                            let (axis,value) = (*axis,Rc::clone(row.get(*axis)?));
                                            row.append_alias(axis,value);
                                        }
                                        RuntimeArrayExtent::ImmutableAffine(axis,transform) => {
                                            let work = roots.ordinary_local_work.get_or_insert(0);
                                            let plan = row.prepare_affine(*axis,row.get(*axis)?,transform,work)?;
                                            row.append_affine(plan);
                                            roots.affine_work.get_or_insert(0);
                                        }
                                    }
                                }
                            }
                        }
                        roots.add(identity, &receiver.ty);
                        continue;
                    }
                    if let Some((place, _, _)) = calls.runtime_index_read_shape(outputs.primary) {
                        let [receiver] = binding.receivers() else { return None; };
                        if !SUSPEND_CALL || !roots.linked_checked_reads || !outputs.secondary.is_empty()
                            || !is_integer_type(&receiver.ty) || !calls.assignments.is_empty()
                            || calls.call_occurrences.iter().any(|site| calls.array_extent_operand(site.ordinal).is_none())
                        { return None; }
                        let read = outputs.primary;
                        match roots.checked_read_resume.take() {
                            Some(CheckedReadResume::Returned { place: resumed_place, read: resumed_read })
                                if (resumed_place, resumed_read) == (place, read) => {}
                            None => {
                                roots.checked_read_resume = Some(CheckedReadResume::Pending { place, read });
                                *cursor = IntegerBlockCursor {
                                    block, next: next.checked_sub(1)?, depth, path, branches, terminal, guard, assignment_call: None };
                                return Some(IntegerControl::PendingCall(ExactCallEffect::CheckedArrayRead { place, read }));
                            }
                            _ => return None,
                        }
                        // This narrow lane tracks declarations without element
                        // writes. The checked read has the full type domain.
                        // No memory operation or concrete value is synthesized.
                        let identity = structure.projected_integer_locals.get(&(block, item.position))?;
                        path.append_local(IntegerSet::from_type(&receiver.ty)?);
                        roots.add(identity, &receiver.ty);
                        continue;
                    }
                }
                #[cfg(feature = "internal-checker")]
                if roots.observed_float_field_read.is_some() {
                    if let Some(id) = structure.projected_f32_locals.get(&(block, item.position)) {
                        let BindingInitialization::Outputs(outputs) = &binding.initialization else { return None; };
                        for row in &mut path.0 {
                            let result = evaluate_current_float(calls, outputs.primary, roots, row)?;
                            row.install_observed_float(id.clone(), result)?;
                        }
                        continue;
                    }
                }
                #[cfg(feature = "internal-checker")]
                if roots.callable_history.is_some() {
                    if let ([receiver], BindingInitialization::Outputs(outputs)) = (binding.receivers(), &binding.initialization) {
                        if receiver.contextual_storage.is_none() && outputs.secondary.is_empty() && receiver.ty == ScalarType::Bool {
                            if let Some(identity) = structure.checker_module_integer_comparison_locals.get(&(block, item.position)) {
                                let (operand, operator, literal) = structure.checker_module_integer_comparisons.get(&outputs.primary)?;
                                let ty = structure.checked_types.expressions.get(operand)?;
                                let place = projected_integer_storage_read(calls, *operand, ty)?;
                                let relation = IntegerRelation::from_operator(operator)?;
                                for row in &mut path.0 {
                                    let value = place.read(row.storage.as_deref()?)?.singleton_value()?;
                                    let result = u8::from(relation.accepts(value.cmp(literal)));
                                    row.cells.push(Rc::new(IntegerSet::singleton(&BigInt::from(result))));
                                }
                                roots.add(identity, &receiver.ty);
                                roots.ordinary_comparison_work.get_or_insert(0);
                                continue;
                            }
                        }
                        if receiver.contextual_storage.is_none() && outputs.secondary.is_empty() && is_integer_type(&receiver.ty) {
                            if let Some(place) = projected_integer_storage_read(calls, outputs.primary, &receiver.ty) {
                                let identity = structure.checker_integer_locals.get(&(block, item.position))?;
                                for row in &mut path.0 {
                                    let value = place.read(row.storage.as_deref()?)?;
                                    row.cells.push(Rc::clone(value));
                                }
                                roots.add(identity, &receiver.ty);
                                continue;
                            }
                            if roots.observed_float_field_read.is_some() {
                                if let Some(identity) = structure.projected_integer_locals.get(&(block, item.position)) {
                                    let mut backed = false;
                                    let mut getter = false;
                                    let mut locals = Vec::new();
                                    if observed_integer::sites(calls, outputs.primary, |_,_,_| backed = true,
                                        |site| getter |= observed_getter_signature(calls, site).is_some(),
                                        |binding, ty| locals.push((binding, ty))).is_some()
                                        && (backed || getter && roots.observed_scalar_getter.is_some()
                                            || observed_locals_are_singletons(roots, &path, &locals)) {
                                        for row in &mut path.0 {
                                            let value = observed_integer::evaluate(calls, outputs.primary, roots, row)?;
                                            row.cells.push(Rc::new(IntegerSet::singleton(&value)));
                                        }
                                        roots.add(identity, &receiver.ty);
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
                if USE_IMPORTED_BOUND && block == structure.root
                    && imports.first().and_then(Option::as_ref).is_some_and(|local| local.position == item.position)
                {
                    let (local, rest) = std::mem::take(imports).split_first_mut()?;
                    *imports = rest;
                    let local = local.take()?;
                    let origin = structure.checker_integer_call_locals.get(&(block, item.position))?;
                    #[cfg(feature = "internal-checker")]
                    if origin.arguments.as_slice().is_empty() { return None; }
                    let [receiver] = binding.receivers() else {
                        return None;
                    };
                    use ImportedScalarArgument as Argument;
                    #[cfg(feature = "internal-checker")]
                    let mut arguments = vec![None; origin.arguments.as_slice().len()];
                    #[cfg(not(feature = "internal-checker"))]
                    let mut arguments = [None; 2];
                    for (slot, (ordinal, argument)) in origin.arguments.as_slice().iter().enumerate() {
                        *arguments.get_mut(slot)? = Some(match argument {
                            CheckerIntegerCallArgument::Literal(value) => Argument::Literal(value),
                            CheckerIntegerCallArgument::ContextualValue => return None,
                            #[cfg(feature = "internal-checker")]
                            CheckerIntegerCallArgument::RankedSelfDescent | CheckerIntegerCallArgument::ExactBoolean(_) | CheckerIntegerCallArgument::AffineLexical { .. } => return None,
                            CheckerIntegerCallArgument::PlainName => {
                                let PlainNameIdentity::Lexical(argument) = calls.prepared_plain_name(*ordinal)? else {
                                    return None;
                                };
                                let (axis, ty) = roots.lookup(argument)?;
                                if structure.checked_types.expressions.get(ordinal)? != ty {
                                    return None;
                                }
                                Argument::Axis(axis)
                            }
                        });
                    }
                    let applies = |guard: &ImportedEntryGuard<'_>| match arguments.get(guard.slot).copied().flatten() {
                        Some(Argument::Literal(value)) => guard.relation.accepts(value.cmp(guard.bound)),
                        Some(Argument::Axis(axis)) => path.0.iter().all(|row| row[axis].every(guard.relation, guard.bound)),
                        None => false,
                    };
                    if !local.guards.iter().all(&applies) {
                        return None;
                    }
                    #[cfg(feature = "internal-checker")]
                    let in_domain = |(slot, domain): (usize, &IntegerSet)| match arguments.get(slot).copied().flatten() {
                        Some(Argument::Literal(value)) => domain.contains(value),
                        Some(Argument::Axis(axis)) => path.0.iter().all(|row| row[axis].is_subset_of(domain)),
                        None => false,
                    };
                    let values = match local.values {
                        ImportedIntegerValues::Ready(values, _) => values,
                        #[cfg(feature = "internal-checker")]
                        ImportedIntegerValues::Shared { result, guards, domain, meter_rectangle, full_ranked_meter } => {
                            if meter_rectangle {
                                let work = roots.ordinary_local_work.get_or_insert(0);
                                let width = origin.arguments.as_slice().len();
                                charge_call_work(work, 1usize.saturating_add(guards.len())
                                    .saturating_add(if full_ranked_meter { width } else { 0 }))?;
                                for row in &path.0 {
                                    let mut cost = row.len().saturating_add(1);
                                    if full_ranked_meter {
                                        // The per-row accounting loop visits literal
                                        // guards as well as guards on caller axes.
                                        cost = cost.saturating_add(guards.len());
                                    }
                                    if matches!(result, ImportedVerifiedReturn::EntryAlias(_) | ImportedVerifiedReturn::EntryAffine { .. }) {
                                        cost = cost.saturating_add(row.equal_axes().len().saturating_mul(2)).saturating_add(2);
                                    }
                                    for guard in guards {
                                        if let Some(Argument::Axis(axis)) = arguments.get(guard.slot).copied().flatten() {
                                            cost = cost.saturating_add(row.get(axis)?.interval_count());
                                        }
                                    }
                                    if full_ranked_meter {
                                        if let Some((slot, domain)) = domain {
                                            if let Some(Argument::Axis(axis)) = arguments.get(slot).copied().flatten() {
                                                cost = cost.saturating_add(row.get(axis)?.interval_count())
                                                    .saturating_add(domain.interval_count());
                                            }
                                        }
                                    }
                                    charge_call_work(work, cost)?;
                                }
                            }
                            if !guards.iter().all(applies) || domain.is_some_and(|domain| !in_domain(domain)) {
                                return None;
                            }
                            let slot = match &result {
                                ImportedVerifiedReturn::Constant { .. } | ImportedVerifiedReturn::PairPartitions(_) | ImportedVerifiedReturn::ProductPartitions(_) => None,
                                ImportedVerifiedReturn::EntryAlias(slot) | ImportedVerifiedReturn::EntryAffine { slot, .. } => Some(*slot),
                                ImportedVerifiedReturn::UnaryPartitions(_) => Some(0),
                            };
                            let alias = if let Some(slot) = slot {
                                let (argument, _) = origin.arguments.as_slice().get(slot)?;
                                if !meter_rectangle || structure.checked_types.expressions.get(argument) != Some(&receiver.ty) {
                                    return None;
                                }
                                Some(arguments.get(slot).copied().flatten()?)
                            } else { None };
                            roots.add(&origin.binding, &receiver.ty);
                            match (result, alias) {
                                (ImportedVerifiedReturn::Constant { values, bound }, None) => {
                                    let values = values.get_or_init(|| Rc::new(IntegerSet::singleton(bound)));
                                    path.append_shared_local(values);
                                }
                                (ImportedVerifiedReturn::EntryAlias(_), Some(Argument::Literal(value))) =>
                                    path.append_local(IntegerSet::singleton(value)),
                                (ImportedVerifiedReturn::EntryAlias(_), Some(Argument::Axis(axis))) => {
                                    for row in &mut path.0 {
                                        let domain = Rc::clone(row.get(axis)?);
                                        row.append_alias(axis, domain);
                                    }
                                }
                                (ImportedVerifiedReturn::EntryAffine { transform, .. }, Some(argument)) => {
                                    let (min, max) = super::typecheck::integer_bounds(&receiver.ty)?;
                                    let work = roots.affine_work.get_or_insert(0);
                                    match argument {
                                        Argument::Literal(value) => {
                                            let result = transform.apply_point(value);
                                            if result < min || result > max { return None; }
                                            path.append_local(IntegerSet::singleton(&result));
                                        }
                                        Argument::Axis(axis) => {
                                            for row in &mut path.0 {
                                                let source = row.get(axis)?;
                                                transform.fits(source, &min, &max)?;
                                                let plan = row.prepare_affine(axis, source, transform, work)?;
                                                row.append_affine(plan);
                                            }
                                        }
                                    }
                                }
                                (ImportedVerifiedReturn::UnaryPartitions(pieces), Some(Argument::Literal(value))) => {
                                    let work = roots.ordinary_local_work.get_or_insert(0);
                                    let returned = singleton_return_from_partitions(pieces, value, &receiver.ty, work)?;
                                    path.append_local(IntegerSet::singleton(&returned));
                                }
                                (ImportedVerifiedReturn::UnaryPartitions(pieces), Some(Argument::Axis(axis))) => {
                                    let mut joined = ScalarOutputRows::Bound(IntegerInputs::default());
                                    transfer_unary_return_partitions(&path.0, axis, roots.axes.get(axis)?.1,
                                        &receiver.ty, roots.axes.len(), pieces, &mut joined, &mut roots.affine_work,
                                        Some(roots.ordinary_local_work.get_or_insert(0)))?;
                                    let ScalarOutputRows::Bound(rows) = joined else { return None; };
                                    path = rows;
                                }
                                (ImportedVerifiedReturn::ProductPartitions(receipt), None) => {
                                    let args = arguments.iter().copied().collect::<Option<Vec<_>>>()?;
                                    let types = origin.arguments.as_slice().iter().map(|(id, _)|structure.checked_types.expressions.get(id)).collect::<Option<Vec<_>>>()?;
                                    path = receipt.attach(&path, &args, &types, &receiver.ty, &mut roots.affine_work, roots.ordinary_local_work.get_or_insert(0))?;
                                }
                                (ImportedVerifiedReturn::PairPartitions(pair), None) => {
                                    let (Some(first), Some(second)) = (arguments[0], arguments[1]) else { return None; };
                                    let [(left, _), (right, _)] = origin.arguments.as_slice() else { return None; };
                                    let types = [structure.checked_types.expressions.get(left)?, structure.checked_types.expressions.get(right)?];
                                    path = transfer_imported_pair_returns(&path.0, [first, second], types, &receiver.ty, pair,
                                        &mut roots.affine_work, roots.ordinary_local_work.get_or_insert(0))?;
                                }
                                _ => return None,
                            }
                            continue;
                        }
                        #[cfg(feature = "internal-checker")]
                        ImportedIntegerValues::Deferred { slot, domain, issue } => {
                            let admitted = !path.is_unreachable() && in_domain((slot, domain));
                            if !admitted {
                                return None;
                            }
                            issue().filter(|values| !values.is_empty())?
                        }
                    };
                    roots.add(&origin.binding, &receiver.ty);
                    path.append_local(values);
                    continue;
                }
                #[cfg(feature = "internal-checker")]
                if let Some(group) = structure.checker_integer_call_groups.get(&(block, item.position)) {
                    let (first, ty) = group.bindings.first()?;
                    if !roots.park_history_call(group.call)
                        && !(SUSPEND_CALL && suspend_integer && roots.allow_ordinary_integer_locals)
                    { return None; }
                    *cursor = IntegerBlockCursor { block, next, depth, path, branches, terminal,
                        guard, assignment_call: None };
                    // Scalar identifies the existing parked operation only.
                    // The continuation recognizes the full typed binding group
                    // and consumes all of its slots together before advancing.
                    return Some(IntegerControl::PendingCall(ExactCallEffect::Scalar {
                        call: group.call, binding: Some(first), ty,
                    }));
                }
                if let Some(origin) = structure.checker_integer_call_locals.get(&(block, item.position)) {
                    if origin.arguments.as_slice().len() > 2 {
                        // Wide canonical calls are only consumed as enrolled
                        // ranked imports above, never by the generic evaluator.
                        return None;
                    }
                    let [receiver] = binding.receivers() else { return None; };
                    #[cfg(feature = "internal-checker")]
                    if let Some(cast) = authored_return.closed_unary_effect(origin.call, ClosedUnaryKind::NonnegativeIndex) {
                        let BindingInitialization::Outputs(outputs) = &binding.initialization else { return None; };
                        if outputs.primary != origin.call || !outputs.secondary.is_empty()
                            || receiver.ty != ScalarType::U64 || receiver.contextual_storage.is_some()
                            || !matches!(origin.arguments.as_slice(), [(argument, CheckerIntegerCallArgument::PlainName)] if *argument == cast.argument)
                        { return None; }
                        let PlainNameIdentity::Lexical(source) = calls.prepared_plain_name(cast.argument)? else { return None; };
                        let (axis, ty) = roots.lookup(source)?;
                        if ty != &cast.input { return None; }
                        let work = roots.ordinary_local_work.get_or_insert(0);
                        charge_call_work(work, path.0.len().saturating_add(12))?;
                        for row in &path.0 {
                            if row.get(axis)?.extremes()?.0.sign() == num_bigint::Sign::Minus { return None; }
                        }
                        // A nonnegative, checked narrow signed value is
                        // identical numerically in the verified u64 result.
                        path.append_ordinary_copy(axis, roots)?;
                        roots.add(&origin.binding, &receiver.ty);
                        continue;
                    }
                    let contextual = matches!(origin.arguments.as_slice(), [(_, CheckerIntegerCallArgument::ContextualValue)]);
                    #[cfg(feature = "internal-checker")]
                    let ordinary_contextual = roots.allow_ordinary_contextual_places;
                    #[cfg(not(feature = "internal-checker"))]
                    let ordinary_contextual = false;
                    if roots.park_history_call(origin.call) || (SUSPEND_CALL && suspend_integer && (!contextual || ordinary_contextual)) {
                        *cursor = IntegerBlockCursor { block, next, depth, path, branches, terminal,
                            #[cfg(feature = "internal-checker")] guard,
                            #[cfg(feature = "internal-checker")] assignment_call: None,
                        };
                        return Some(IntegerControl::PendingCall(ExactCallEffect::Scalar {
                            call: origin.call, binding: Some(&origin.binding), ty: &receiver.ty,
                        }));
                    }
                    #[cfg(feature = "internal-checker")]
                    if origin.arguments.as_slice().is_empty()
                        || origin.arguments.as_slice().iter().any(|(_, argument)| matches!(argument,
                            CheckerIntegerCallArgument::RankedSelfDescent | CheckerIntegerCallArgument::ExactBoolean(_) | CheckerIntegerCallArgument::AffineLexical { .. }))
                    {
                        // Nullary, ranked and Bool typed origins are consumed
                        // only by the explicitly gated exact stack.
                        return None;
                    }
                    let handle = handle_call.as_mut()?;
                    let signature = calls.checked_call_signatures.get(&origin.call)?;
                    #[cfg(feature = "internal-checker")]
                    if let Some(histories) = roots.callable_history {
                        if contextual || !(1..=2).contains(&signature.parameters.len()) { return None; }
                        let span = calls.occurrences.get(origin.call.0)?.span;
                        let mut survivors = IntegerInputs::default();
                        for mut row in std::mem::take(&mut path.0) {
                            let mut tracker = histories.borrow_mut();
                            tracker.charge(row.len().saturating_add(3))?;
                            let call = tracker.boundary(span, false);
                            tracker.append(&mut row, call);
                            if !tracker.shared { tracker.outgoing_call = Some(tracker.steps(row.callable_history)?); }
                            drop(tracker);
                            let exact = IntegerInputs(vec![row]);
                            let argument = if signature.parameters.len() == 2 {
                                nested_pair_argument(calls, origin.call, roots, &exact, true, histories.borrow().shared, true, false, None)?
                            } else {
                                actual_nested_argument(calls, origin.call, roots, &exact, true, false, None)
                            };
                            let mut operands = argument.callable_history_operands(histories.borrow().shared)?;
                            if argument.shared_scalar_history_factor() {
                                // The child reports a unary receipt for the
                                // one independent caller coordinate.
                                operands[1]=None;
                            }
                            let result = handle(calls, origin.call, signature, argument, &receiver.ty)?;
                            let mut tracker = histories.borrow_mut();
                            if let [Some(first), Some(second)] = operands {
                                let steps = tracker.scalar_return_steps.take()?;
                                let ActualCallResult::PartitionedIntegerPair(pair) = result else { return None; };
                                let axes = [first, second].map(|operand| match operand {
                                    CallableHistoryOperand::Axis(_, axis) => Some(axis), CallableHistoryOperand::Exact(_) => None,
                                });
                                if pair.caller_axes != [0, 1] || pair.pieces.len() != steps.len()
                                    || (axes == [None, None] && steps.len() != 1)
                                { return None; }
                                let types = [&signature.parameters[0], &signature.parameters[1]];
                                let original = exact.0.first()?;
                                for (piece, steps) in pair.pieces.into_iter().zip(steps) {
                                    if piece.anchor != 1 { return None; }
                                    tracker.charge(1)?;
                                    let mut work = tracker.work.get();
                                    let mut output = ScalarOutputRows::Bound(IntegerInputs::default());
                                    let affine = attach_pair_return(original, axes, types, &receiver.ty,
                                        piece.inputs, &piece.output, &mut output, &mut work)?;
                                    if affine { roots.affine_work.get_or_insert(0); }
                                    let ScalarOutputRows::Bound(rows) = output else { return None; };
                                    let mut constraints=Vec::new();
                                    for order in piece.orders {
                                        if let (Some(left),Some(right))=(axes[order.left],axes[order.right]) {
                                            constraints.push(order.remap(left,right));
                                        }
                                    }
                                    let mut composed=Vec::new();
                                    for row in rows.0 {
                                        composed.extend(row.normalize_orders(&constraints,&mut work)?.0);
                                    }
                                    tracker.work.set(work);
                                    for mut row in composed {
                                        tracker.resume_history(&mut row, &steps)?;
                                        let returned = tracker.boundary(span, true);
                                        tracker.append(&mut row, returned);
                                        survivors.0.push(row);
                                    }
                                }
                                continue;
                            }
                            drop(tracker);
                            append_unary_history_return(histories, &exact, operands, result,
                                &receiver.ty, span, roots, &mut survivors)?;
                        }
                        roots.add(&origin.binding, &receiver.ty);
                        path = survivors;
                        continue;
                    }
                    let argument = actual_nested_argument(calls, origin.call, roots, &path, false, false, None);
                    #[cfg(feature = "internal-checker")]
                    let argument = if contextual {
                        let NestedIntegerArgument::Single(Some(exact)) = argument else { return None; };
                        NestedIntegerArgument::ContextualValue(exact)
                    } else {
                        argument
                    };
                    #[cfg(not(feature = "internal-checker"))]
                    if contextual {
                        return None;
                    }
                    #[cfg(feature = "internal-checker")]
                    let argument = match argument {
                        NestedIntegerArgument::Single(Some(exact)) if COLLECT && block == structure.root
                            && structure.checker_integer_call_locals.len() > 1
                            && matches!(origin.arguments.as_slice(), [(_, CheckerIntegerCallArgument::PlainName)]) =>
                        {
                            NestedIntegerArgument::RootLexical(exact)
                        }
                        argument => argument,
                    };
                    let ActualCallResult::Integer(value) = handle(calls, origin.call, signature, argument, &receiver.ty)? else {
                        return None;
                    };
                    roots.add(&origin.binding, &receiver.ty);
                    path.append_local(IntegerSet::singleton(&value));
                    continue;
                }
                if let [receiver] = binding.receivers() {
                    if let Some(identity) = &receiver.contextual_storage {
                        #[cfg(feature = "internal-checker")]
                        if receiver.ty == ScalarType::Bool && roots.allow_symbolic_contextual_bool {
                            let BindingInitialization::Outputs(outputs) = &binding.initialization else { return None; };
                            if !outputs.secondary.is_empty() || structure.checker_integer_locals.get(&(block, item.position))? != identity {
                                return None;
                            }
                            match contextual_boolean_source(calls, roots, outputs.primary)? {
                                ParallelScalarSource::Copy(axis) => path.append_ordinary_copy(axis, roots)?,
                                ParallelScalarSource::Affine(..) => return None,
                                ParallelScalarSource::Literal(value) => {
                                    let work = roots.ordinary_local_work.get_or_insert(0);
                                    for row in &path.0 {
                                        let growth = if row.len() == row.cells.capacity() { row.len() } else { 0 };
                                        charge_call_work(work, growth.saturating_add(1))?;
                                    }
                                    path.append_shared_local(&value);
                                }
                            }
                            roots.add(identity, &receiver.ty);
                            continue;
                        }
                        #[cfg(feature = "internal-checker")]
                        if receiver.ty == ScalarType::Bool && roots.allow_exact_contextual_bool {
                            let BindingInitialization::Outputs(outputs) = &binding.initialization else { return None; };
                            if !outputs.secondary.is_empty() { return None; }
                            let registered = structure.checker_integer_locals.get(&(block, item.position))?;
                            if registered != identity { return None; }
                            let [row] = path.0.as_slice() else { return None; };
                            if row.affine.is_some() || row.entry.is_some() { return None; }
                            let growth = row.len().checked_mul(3)?.checked_add(4)?;
                            charge_call_work(roots.ordinary_local_work.get_or_insert(0), growth)?;
                            let value = exact_contextual_boolean_value(calls, roots, row, outputs.primary)?;
                            roots.add(identity, &receiver.ty);
                            path.append_shared_local(&value);
                            continue;
                        }
                        if !super::typecheck::is_integer_type(&receiver.ty) {
                            return None;
                        }
                        let BindingInitialization::Outputs(outputs) = &binding.initialization else { return None; };
                        #[cfg(feature = "internal-checker")]
                        if roots.allow_ordinary_contextual_places
                            && structure.checker_contextual_declarations.contains(&(block, item.position))
                            && !structure.checker_integer_literals.contains_key(&outputs.primary)
                        {
                            let PlainNameIdentity::Lexical(source) = calls.prepared_plain_name(outputs.primary)? else { return None; };
                            let (axis, ty) = roots.lookup(source)?;
                            if ty != &receiver.ty || !outputs.secondary.is_empty()
                                || structure.checked_types.expressions.get(&outputs.primary)? != ty
                            {
                                return None;
                            }
                            let identity = structure.checker_integer_locals.get(&(block, item.position))
                                .filter(|prepared| *prepared == identity)?;
                            // The prepared source denotes the still-active outer
                            // place (or lexical value) before this declaration.
                            path.append_ordinary_copy(axis, roots)?;
                            roots.add(identity, &receiver.ty);
                            continue;
                        }
                        let value = if let Some(literal) = structure.checker_integer_literals.get(&outputs.primary) {
                            Rc::new(IntegerSet::singleton(literal))
                        } else {
                            if !structure.checker_contextual_occurrences.contains(&outputs.primary) {
                                return None;
                            }
                            let PlainNameIdentity::Lexical(source) = calls.prepared_plain_name(outputs.primary)? else { return None; };
                            let (axis, ty) = roots.lookup(source)?;
                            if ty != &receiver.ty {
                                return None;
                            }
                            Rc::clone(path.singleton_axis(axis)?.1)
                        };
                        let identity = structure.checker_integer_locals.get(&(block, item.position))
                            .filter(|prepared| *prepared == identity)?;
                        roots.add(identity, &receiver.ty);
                        path.append_shared_local(&value);
                        continue;
                    }
                }
                #[cfg(feature = "internal-checker")]
                if structure.checker_selected_snapshots.contains(&(block, item.position))
                    || ((Authored::OBSERVE_FIXED_ARRAY || Authored::OBSERVE_RUNTIME_FIXED_INDEX)
                        && (structure.checker_snapshot_locals.contains_key(&(block, item.position))
                        || structure.checker_snapshot_copies.contains_key(&(block, item.position))))
                {
                    // Legacy early-failure checks do not materialize authored state.
                    // Array proof observations borrow the live captures without publishing axes.
                    if !COLLECT && !Authored::OBSERVE_FIXED_ARRAY { return None; }
                    // Exact typed aggregate copies share the already-live
                    // construction captures. They add no witness columns.
                    if structure.checker_snapshot_copies.contains_key(&(block, item.position)) { continue; }
                    let shape = structure.checker_snapshot_locals.get(&(block, item.position))?;
                    if shape.has_affine_leaf && !roots.allow_extended_scalar_locals && !roots.allow_snapshot_history { return None; }
                    use super::checker_directive::CheckerSnapshotOperand;
                    for field in shape.leaves.iter() {
                        match &field.operand {
                            CheckerSnapshotOperand::Binding(binding) => {
                                let (axis, ty) = roots.lookup(binding)?;
                                if ty != &field.ty { return None; }
                                path.append_ordinary_copy(axis, roots)?;
                            }
                            CheckerSnapshotOperand::Affine { source, operator, literal, source_on_left } => {
                                let (operation, left, right) = checked_snapshot_operation(
                                    roots, &field.ty, source, operator, literal, *source_on_left,
                                )?;
                                path.append_ordinary_calculation(operation, left, right,
                                    &field.ty, &mut roots.ordinary_local_work, &mut roots.affine_work)?;
                            }
                            CheckerSnapshotOperand::Literal(value) => {
                                let work = roots.ordinary_local_work.get_or_insert(0);
                                charge_call_work(work, path.0.len().saturating_add(1))?;
                                path.append_local(IntegerSet::singleton(value));
                            }
                        }
                        roots.add(&field.capture, &field.ty);
                    }
                    continue;
                }
                #[cfg(feature = "internal-checker")]
                let exact_imported_match = block == structure.root
                    && authored_return.imported_enum_match_position() == Some(item.position);
                #[cfg(feature = "internal-checker")]
                let history_match = roots.callable_history.is_some()
                    && structure.checker_ordinary_scalar_locals.get(&(block, item.position)).is_some_and(|origin|
                        matches!(&origin.kind, super::reference::CheckerOrdinaryScalarLocalKind::EnumMatch { qualified_prefix: false, .. }));
                #[cfg(feature = "internal-checker")]
                let history_snapshot_read = roots.allow_snapshot_history
                    && structure.checker_ordinary_scalar_locals.get(&(block, item.position)).is_some_and(|origin|
                        matches!(&origin.kind, super::reference::CheckerOrdinaryScalarLocalKind::SnapshotRead {
                            index: super::reference::CheckerSnapshotReadIndex::Leaf(_), .. })
                        || ((roots.allow_extended_scalar_locals
                                || (roots.linked_checked_reads && calls.fixed_index_read_shape(origin.source).is_some()))
                            && matches!(&origin.kind, super::reference::CheckerOrdinaryScalarLocalKind::SnapshotRead {
                                index: super::reference::CheckerSnapshotReadIndex::ArrayPath(_), .. })));
                #[cfg(feature = "internal-checker")]
                let history_exact_integer = roots.callable_history.is_some()
                    && !roots.allow_ordinary_integer_locals
                    && structure.checker_ordinary_scalar_locals.get(&(block, item.position)).is_some_and(|origin| {
                        let [receiver] = binding.receivers() else { return false; };
                        if !is_integer_type(&receiver.ty) { return false; }
                        let singleton_axis = |axis: usize| path.0.iter().all(|row| row.get(axis)
                            .is_some_and(|cell| cell.singleton_value().is_some()));
                        use super::reference::CheckerOrdinaryScalarLocalKind as Local;
                        match &origin.kind {
                            Local::Copy => match calls.prepared_plain_name(origin.source) {
                                Some(PlainNameIdentity::Lexical(source))=>roots.lookup(source)
                                    .is_some_and(|(axis,ty)| ty == &receiver.ty && singleton_axis(axis)),
                                _=>false,
                            },
                            Local::Arithmetic { operands, .. } => operands.iter().all(|operand| {
                                ordinary_local_operand(calls,roots,&receiver.ty,operand).is_some_and(|(literal,axis)|
                                    literal.is_some_and(|value| super::typecheck::integer_literal_fits_type(value,&receiver.ty))
                                    || axis.is_some_and(singleton_axis))
                            }),
                            _=>false,
                        }
                    });
                #[cfg(feature = "internal-checker")]
                let history_affine_local = roots.allow_symbolic_history_locals
                    && structure.checker_ordinary_scalar_locals.get(&(block, item.position)).is_some_and(|origin| {
                        use super::reference::CheckerOrdinaryScalarLocalKind as Local;
                        matches!(binding.receivers(), [receiver] if is_integer_type(&receiver.ty))
                            && matches!(&origin.kind, Local::Copy | Local::Arithmetic {
                                operator: BinaryOperator::Add | BinaryOperator::Subtract, ..
                            })
                    });
                #[cfg(feature = "internal-checker")]
                let ordinary_bool_comparison = roots.ordinary_comparison_work.is_some()
                    && structure.checker_ordinary_scalar_locals.get(&(block, item.position)).is_some_and(|origin|
                        matches!(&origin.kind, super::reference::CheckerOrdinaryScalarLocalKind::BoolComparison(_)));
                #[cfg(feature = "internal-checker")]
                if roots.allow_ordinary_integer_locals || exact_imported_match || history_match
                    || history_snapshot_read || history_exact_integer || history_affine_local || ordinary_bool_comparison {
                    if let Some(origin) = structure.checker_ordinary_scalar_locals.get(&(block, item.position)) {
                        let [receiver] = binding.receivers() else { return None; };
                        let BindingInitialization::Outputs(outputs) = &binding.initialization else { return None; };
                        if origin.source != outputs.primary || !outputs.secondary.is_empty()
                            || receiver.contextual_storage.is_some()
                            || structure.checked_types.expressions.get(&origin.source)? != &receiver.ty
                        {
                            return None;
                        }
                        if exact_imported_match && !matches!(&origin.kind,
                            super::reference::CheckerOrdinaryScalarLocalKind::EnumMatch { qualified_prefix: true, .. })
                        {
                            return None;
                        }
                        match &origin.kind {
                            super::reference::CheckerOrdinaryScalarLocalKind::Copy => {
                                let PlainNameIdentity::Lexical(source) = calls.prepared_plain_name(origin.source)? else { return None; };
                                let (axis, ty) = roots.lookup(source)?;
                                if ty != &receiver.ty { return None; }
                                // Read the old binding before installing the new one.
                                path.append_ordinary_copy(axis, roots)?;
                            }
                            super::reference::CheckerOrdinaryScalarLocalKind::SnapshotRead { shape, index } => {
                                use super::reference::{CheckerSnapshotArrayOffset, CheckerSnapshotReadIndex};
                                if !roots.allow_extended_scalar_locals && !history_snapshot_read { return None; }
                                match index {
                                    CheckerSnapshotReadIndex::Leaf(leaf) => {
                                        let field = shape.leaves.get(*leaf)?;
                                        let (axis, ty) = roots.lookup(&field.capture)?;
                                        if ty != &receiver.ty || field.ty != *ty { return None; }
                                        path.append_ordinary_copy(axis, roots)?;
                                    }
                                    CheckerSnapshotReadIndex::ArrayPath(prepared) => {
                                        if let Some(shape) = (SUSPEND_CALL && roots.linked_checked_reads)
                                            .then(|| calls.fixed_index_read_shape(origin.source)).flatten()
                                        {
                                            let read = origin.source;
                                            let place = shape.place;
                                            match roots.checked_read_resume.take() {
                                                Some(CheckedReadResume::Returned { place: resumed_place, read: resumed_read })
                                                    if (resumed_place, resumed_read) == (place, read) => {}
                                                None => {
                                                    roots.checked_read_resume = Some(CheckedReadResume::Pending { place, read });
                                                    *cursor = IntegerBlockCursor {
                                                        block, next: next.checked_sub(1)?, depth, path, branches, terminal, guard, assignment_call: None };
                                                    return Some(IntegerControl::PendingCall(ExactCallEffect::CheckedArrayRead { place, read }));
                                                }
                                                _ => return None,
                                            }
                                        }
                                        charge_call_work(roots.ordinary_local_work.get_or_insert(0), prepared.len().saturating_add(1))?;
                                        let mut steps = Vec::with_capacity(prepared.len());
                                        for step in prepared.iter() {
                                            let index = match step.offset {
                                                CheckerSnapshotArrayOffset::Literal(index) => SnapshotIndexValue::Literal(index),
                                                CheckerSnapshotArrayOffset::Lexical(index) => {
                                                    let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(index)?
                                                        else { return None; };
                                                    let (axis, ty) = roots.lookup(binding)?;
                                                    if *ty != ScalarType::U64 { return None; }
                                                    SnapshotIndexValue::Axis(axis)
                                                }
                                            };
                                            steps.push((step.length, index));
                                        }
                                        let by_binding = &roots.by_binding;
                                        let axes = &roots.axes;
                                        let field_axis = |leaf: usize| {
                                            let field = shape.leaves.get(leaf)?;
                                            let axis = *by_binding.get(&field.capture)?;
                                            (axes.get(axis)?.1 == &receiver.ty && field.ty == receiver.ty).then_some(axis)
                                        };
                                        path = path.bounded_snapshot_path(&shape.root, &steps, field_axis,
                                            roots.ordinary_local_work.get_or_insert(0))?;
                                        if Authored::OBSERVE_RUNTIME_FIXED_INDEX && !path.is_unreachable() {
                                            if let [step] = prepared.as_ref() {
                                                if matches!(step.offset, CheckerSnapshotArrayOffset::Lexical(_)) {
                                                    charge_call_work(roots.ordinary_local_work.get_or_insert(0), 1)?;
                                                    authored_return.observe_runtime_fixed_index(origin, step.length)?;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            super::reference::CheckerOrdinaryScalarLocalKind::EnumMatch { transfer, qualified_prefix } => {
                                if if *qualified_prefix { !exact_imported_match } else { !roots.allow_extended_scalar_locals && !history_match } {
                                    return None;
                                }
                                path = bind_enum_match_value(roots, path, transfer, &receiver.ty)?;
                            }
                            super::reference::CheckerOrdinaryScalarLocalKind::Conditional => {
                                if !roots.allow_extended_scalar_locals && roots.mixed_guard_plan.is_none() { return None; }
                                path = if (authored_return.discards_closed_float_output() || roots.mixed_guard_plan.is_some()) && is_integer_type(&receiver.ty) {
                                    bind_closed_integer_conditional_local(calls, roots, path, origin.source, &receiver.ty)?
                                } else {
                                    bind_conditional_scalar_local(calls, roots, path, origin.source, &receiver.ty)?
                                };
                            }
                            super::reference::CheckerOrdinaryScalarLocalKind::BoolCall(call) => {
                                if receiver.ty != ScalarType::Bool
                                    || !(SUSPEND_CALL && suspend_integer
                                        || roots.allow_projected_guard_calls && roots.callable_history.is_some())
                                { return None; }
                                *cursor = IntegerBlockCursor { block, next, depth, path, branches, terminal,
                            #[cfg(feature = "internal-checker")] guard,
                            #[cfg(feature = "internal-checker")] assignment_call: None,
                        };
                                return Some(IntegerControl::PendingCall(ExactCallEffect::Scalar {
                                    call: *call, binding: Some(&origin.binding), ty: &receiver.ty,
                                }));
                            }
                            super::reference::CheckerOrdinaryScalarLocalKind::BoolComparison(comparison) => {
                                if receiver.ty != ScalarType::Bool { return None; }
                                let axes = prepared_comparison_axes(roots, comparison)?;
                                let work = roots.ordinary_comparison_work.as_mut()?;
                                let [mut false_rows, mut true_rows] =
                                    path.ordinary_comparison(axes, comparison.relation, [true, true], work)?;
                                false_rows.append_local(IntegerSet::singleton(&BigInt::from(0u8)));
                                true_rows.append_local(IntegerSet::singleton(&BigInt::from(1u8)));
                                false_rows.0.extend(true_rows.0);
                                path = false_rows;
                            }
                            super::reference::CheckerOrdinaryScalarLocalKind::BoolLiteral(value) => {
                                if receiver.ty != ScalarType::Bool { return None; }
                                let work = roots.ordinary_local_work.get_or_insert(0);
                                charge_call_work(work, path.0.len().saturating_add(1))?;
                                path.append_local(IntegerSet::singleton(&BigInt::from(u8::from(*value))));
                            }
                            super::reference::CheckerOrdinaryScalarLocalKind::Arithmetic { operator, operands } => {
                                let operation = AuthoredIntegerOperation::checked(operator)?;
                                let operand = |operand| ordinary_local_operand(calls, roots, &receiver.ty, operand);
                                let left = operand(&operands[0])?;
                                let right = operand(&operands[1])?;
                                if history_exact_integer {
                                    // Re-evaluate the original operation on this
                                    // reaching row; the ingress certificate never
                                    // supplies replacement values to the walker.
                                    for row in &mut path.0 {
                                        let at = |(known,axis):IntegerCalculationOperand<'_>| {
                                            if let Some(value)=known { return Some(value.clone()); }
                                            Some(row.get(axis?)?.singleton_value()?.clone())
                                        };
                                        let result=apply_observed_integer_operator(&receiver.ty,operator,at(left)?,at(right)?)?;
                                        row.cells.push(Rc::new(IntegerSet::singleton(&result)));
                                    }
                                } else if roots.closed_additive_guards
                                    && matches!(operation, AuthoredIntegerOperation::Add | AuthoredIntegerOperation::Subtract
                                        | AuthoredIntegerOperation::Multiply)
                                {
                                    let work = roots.ordinary_local_work.get_or_insert(0);
                                    for row in &mut path.0 {
                                        row.append_additive(operation, left, right, &receiver.ty, work)?;
                                    }
                                } else if matches!(operation, AuthoredIntegerOperation::Multiply | AuthoredIntegerOperation::Divide
                                    | AuthoredIntegerOperation::Remainder)
                                {
                                    if !roots.allow_extended_scalar_locals { return None; }
                                    let work = roots.ordinary_local_work.get_or_insert(0);
                                    if has_exact_extended_integer_identity(&path, operation, left, right) {
                                        path.append_ordinary_calculation(operation, left, right, &receiver.ty,
                                            &mut roots.ordinary_local_work, &mut roots.affine_work)?;
                                    } else if authored_return.models_closed_radix() && block == structure.root
                                        && matches!(operation, AuthoredIntegerOperation::Divide | AuthoredIntegerOperation::Remainder)
                                        && left.1.is_some_and(|axis| axis < roots.parameters)
                                        && right.0.is_some_and(|value| value.sign() == num_bigint::Sign::Plus)
                                        && is_integer_type(&receiver.ty)
                                    {
                                        // The same exact relation applies on unsigned lanes:
                                        // their declared type admits only the nonnegative half.
                                        path = path.bind_closed_radix(operation, left.1?, right.0?, &receiver.ty, work)?;
                                    } else {
                                        path = path.finite_ordinary_calculation(operation, left, right, &receiver.ty, work)?;
                                    }
                                } else {
                                    path.append_ordinary_calculation(operation, left, right, &receiver.ty,
                                        &mut roots.ordinary_local_work, &mut roots.affine_work)?;
                                }
                            }
                        }
                        roots.add(&origin.binding, &receiver.ty);
                        continue;
                    }
                }
                #[cfg(feature = "internal-checker")]
                if roots.allow_ordinary_contextual_places {
                    if let Some(identity) = structure.checker_contextual_read_locals.get(&(block, item.position)) {
                        let [receiver] = binding.receivers() else { return None; };
                        let BindingInitialization::Outputs(outputs) = &binding.initialization else { return None; };
                        if receiver.contextual_storage.is_some() || !outputs.secondary.is_empty()
                            || !structure.checker_contextual_occurrences.contains(&outputs.primary)
                        {
                            return None;
                        }
                        let PlainNameIdentity::Lexical(source) = calls.prepared_plain_name(outputs.primary)? else { return None; };
                        let (axis, ty) = roots.lookup(source)?;
                        if ty != &receiver.ty || structure.checked_types.expressions.get(&outputs.primary)? != ty {
                            return None;
                        }
                        path.append_ordinary_copy(axis, roots)?;
                        roots.add(identity, &receiver.ty);
                        continue;
                    }
                }
                #[cfg(feature = "internal-checker")]
                if roots.allow_ordinary_integer_locals && structure.checker_has_exact_nested_integer_local {
                    if let ([receiver], BindingInitialization::Outputs(outputs), Some(identity)) = (
                        binding.receivers(), &binding.initialization,
                        structure.projected_integer_locals.get(&(block,item.position)),
                    ) {
                        if receiver.contextual_storage.is_none() && outputs.secondary.is_empty()
                            && is_integer_type(&receiver.ty)
                            && structure.prepared_exact_integer_binary(outputs.primary).is_some()
                        {
                            if let Some(program) = exact_integer_tree(calls, roots, outputs.primary, &receiver.ty) {
                                path.append_exact_integer_tree(&program, roots.closed_additive_guards,
                                    roots.ordinary_local_work.get_or_insert(0))?;
                                roots.add(identity,&receiver.ty);
                                continue;
                            }
                        }
                    }
                }
                if let Some((identity, ty, value)) = integer_local(calls, binding, block, item.position) {
                    roots.add(identity, ty);
                    path.append_local(IntegerSet::singleton(value));
                } else {
                    if !COLLECT || USE_IMPORTED_BOUND
                        || !failures.as_deref().is_some_and(|failure| failure.allow_contextual_local_transfers)
                    {
                        return None;
                    }
                    let identity = structure.checker_contextual_read_locals.get(&(block, item.position))?;
                    let [receiver] = binding.receivers() else { return None; };
                    let BindingInitialization::Outputs(outputs) = &binding.initialization else { return None; };
                    let PlainNameIdentity::Lexical(source) = calls.prepared_plain_name(outputs.primary)? else { return None; };
                    let (axis, ty) = roots.lookup(source)?;
                    if ty != &receiver.ty {
                        return None;
                    }
                    let value = Rc::clone(path.singleton_axis(axis)?.1);
                    roots.add(identity, &receiver.ty);
                    path.append_shared_local(&value);
                }
            }
        }
    }
}

/// A policy invocation borrows the reached caller point. Pending and
/// returned are disjoint; only the ordinary child-return edge can release
/// the original read's continuation.
#[cfg(feature = "internal-checker")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CheckedReadResume {
    Pending { place: OccurrenceOrdinal, read: OccurrenceOrdinal },
    Returned { place: OccurrenceOrdinal, read: OccurrenceOrdinal },
}

#[derive(Clone, Copy)]
pub(super) enum ExactCallEffect<'a> {
    Unit(OccurrenceOrdinal),
    Scalar { call: OccurrenceOrdinal, binding: Option<&'a ReferenceBindingId>, ty: &'a ScalarType },
    #[cfg(feature = "internal-checker")]
    TailInteger { call: OccurrenceOrdinal, ty: &'a ScalarType },
    #[cfg(feature = "internal-checker")]
    AssignmentScalar { call: OccurrenceOrdinal, ty: &'a ScalarType },
    #[cfg(feature = "internal-checker")]
    CheckedArrayRead { place: OccurrenceOrdinal, read: OccurrenceOrdinal },
}

impl ExactCallEffect<'_> {
    pub(super) fn occurrence(self) -> OccurrenceOrdinal {
        match self {
            Self::Unit(call) | Self::Scalar { call, .. } => call,
            #[cfg(feature = "internal-checker")]
            Self::TailInteger { call, .. } | Self::AssignmentScalar { call, .. } => call,
            #[cfg(feature = "internal-checker")]
            Self::CheckedArrayRead { place, .. } => place,
        }
    }

    pub(super) fn expected(&self) -> &ScalarType {
        match self {
            Self::Unit(_) => &ScalarType::Unit,
            Self::Scalar { ty, .. } => ty,
            #[cfg(feature = "internal-checker")]
            Self::TailInteger { ty, .. } | Self::AssignmentScalar { ty, .. } => ty,
            #[cfg(feature = "internal-checker")]
            Self::CheckedArrayRead { .. } => &ScalarType::Unit,
        }
    }
}

pub(super) enum ExactCallProgress<'a> {
    Pending(ExactCallEffect<'a>),
    Done { active: bool, result: ActualCallResult },
    Failed(IntegerCheckFailure<'a>),
}

fn charge_partition_capture(retained: &mut usize, path: &IntegerInputs, axes: usize) -> Option<()> {
    let mut work = retained.saturating_add(axes).saturating_add(1);
    for row in &path.0 {
        work = work.saturating_add(1).saturating_add(row.len()).saturating_add(row.equal_axes().len());
        if let Some(ProjectedEntry::Detached(domain)) = row.entry.as_deref() {
            work = work.saturating_add(domain.interval_count());
        }
        for domain in row.iter() {
            work = work.saturating_add(domain.interval_count());
        }
    }
    *retained = work;
    Some(())
}

#[test]
fn symbolic_return_capture_charges_retained_rows_before_committing() {
    let row = vec![Rc::new(IntegerSet::singleton(&BigInt::from(1))); 16];
    let small = IntegerInputs::from_cells(vec![row.clone(); 16]);
    let large = IntegerInputs::from_cells(vec![row.clone(); 128]);
    let mut retained = 0;
    assert_eq!(charge_partition_capture(&mut retained, &small, row.len()), Some(()));
    let first = retained;
    assert_eq!(charge_partition_capture(&mut retained, &small, row.len()), Some(()));
    assert_eq!(retained, first * 2);
    assert_eq!(charge_partition_capture(&mut retained, &large, row.len()), Some(()));
    assert_eq!(retained, first * 2 + row.len() + 1 + 128 * (1 + row.len() * 2));
    assert!(retained > FORMER_TRANSFER_CEILING);
    let mut saturated = usize::MAX - 1;
    assert_eq!(charge_partition_capture(&mut saturated, &large, row.len()), Some(()));
    assert_eq!(saturated, usize::MAX);
}

enum ScalarOutputRows {
    Bound(IntegerInputs),
    #[cfg(feature = "internal-checker")]
    Guard { lanes: [IntegerInputs; 2], work: usize },
}

#[cfg(feature = "internal-checker")]
pub(super) fn bool_result_lane(value: &BigInt) -> Option<usize> {
    use num_bigint::Sign::{NoSign, Plus};
    match (value.sign(), value.bits()) {
        (NoSign, 0) => Some(0),
        (Plus, 1) => Some(1),
        _ => None,
    }
}

impl ScalarOutputRows {
    fn push_singleton(&mut self, mut row: IntegerRow, output: Rc<IntegerSet>) -> Option<()> {
        match self {
            Self::Bound(rows) => { row.push(output); rows.0.push(row); }
            #[cfg(feature = "internal-checker")]
            Self::Guard { lanes, work } => {
                charge_call_work(work, 1)?;
                let lane = bool_result_lane(output.singleton_value()?)?;
                lanes[lane].0.push(row);
            }
        }
        Some(())
    }

    fn push_alias(&mut self, mut row: IntegerRow, axis: usize) -> Option<()> {
        match self {
            Self::Bound(rows) => {
                row.append_alias(axis, Rc::clone(&row[axis]));
                rows.0.push(row);
            }
            #[cfg(feature = "internal-checker")]
            Self::Guard { lanes, work } => {
                charge_call_work(work, 1)?;
                if let Some(exact) = row[axis].singleton_value() {
                    lanes[bool_result_lane(exact)?].0.push(row);
                    return Some(());
                }
                let (low, high) = row[axis].extremes()?;
                if (bool_result_lane(low)?, bool_result_lane(high)?) != (0, 1) || row.affine_touches(axis) {
                    return None;
                }
                // Only a truly broad Boolean alias needs two rows. Restrict
                // its existing typed axis so aliases of that input refine.
                let cost = row.len().saturating_add(2usize.saturating_mul(row.equal_axes().len())).saturating_add(4);
                charge_call_work(work, cost)?;
                let mut no = row.clone();
                no.replace_domain(axis, Rc::new(IntegerSet::singleton(&0u8.into())));
                row.replace_domain(axis, Rc::new(IntegerSet::singleton(&1u8.into())));
                lanes[0].0.push(no);
                lanes[1].0.push(row);
            }
        }
        Some(())
    }

    fn push_affine(&mut self, mut row: IntegerRow, plan: AffineAppend) -> Option<()> {
        match self {
            Self::Bound(rows) => { row.append_affine(plan); rows.0.push(row); Some(()) }
            #[cfg(feature = "internal-checker")]
            Self::Guard { .. } => None,
        }
    }
}

// Attach a paired return to the invocation's own caller row. A fresh call
// already supplies row-relative cells; a verified import intersects its
// declaration-relative cells with the call arguments before attaching them.
fn attach_pair_return(
    row: &IntegerRow, axes: [Option<usize>; 2], types: [&ScalarType; 2], ty: &ScalarType,
    cells: [Rc<IntegerSet>; 2], output: &IntegerPairPartitionOutput, joined: &mut ScalarOutputRows,
    work: &mut usize,
) -> Option<bool> {
    let intervals = [cells[0].interval_count(), cells[1].interval_count()];
    let base = row.len().checked_add(1)?
        .checked_add(3usize.checked_mul(row.equal_axes().len())?)?
        .checked_add(intervals[0])?.checked_add(intervals[1])?;
    charge_call_work(work, base)?;
    match axes {
        [Some(first), Some(second)] => row.charge_affine_pair([first, second], intervals, work)?,
        [Some(axis), None] => row.charge_affine_replacement(axis, intervals[0], work)?,
        [None, Some(axis)] => row.charge_affine_replacement(axis, intervals[1], work)?,
        [None, None] => (),
    }
    charge_call_work(work, 0)?;
    let mut affine = None;
    let mut fixed = None;
    match output {
        IntegerPairPartitionOutput::Singleton(output) => fixed = Some(Rc::clone(output)),
        IntegerPairPartitionOutput::InputAlias(slot) | IntegerPairPartitionOutput::InputAffine(slot, _) => {
            if types.get(*slot)? != &ty { return None; }
            charge_call_work(work, 1)?;
            let transform = match output {
                IntegerPairPartitionOutput::InputAffine(_, transform) => Some(transform),
                _ => None,
            };
            let cell = cells.get(*slot)?;
            if let Some(axis) = axes[*slot] {
                if let Some(transform) = transform {
                    let (min, max) = super::typecheck::integer_bounds(ty)?;
                    transform.fits(cell, &min, &max)?;
                    affine = Some(row.prepare_affine(axis, cell, transform, work)?);
                }
            } else {
                // Only the verified import can supply a literal argument.
                #[cfg(not(feature = "internal-checker"))]
                return None;
                #[cfg(feature = "internal-checker")]
                {
                    let input = cell.singleton_value()?;
                    fixed = Some(if let Some(transform) = transform {
                        let value = transform.apply_point(input);
                        if !super::typecheck::integer_literal_fits_type(&value, ty) { return None; }
                        Rc::new(IntegerSet::singleton(&value))
                    } else {
                        Rc::clone(cell)
                    });
                }
            }
        }
    }
    let mut row = row.clone();
    let [left, right] = cells;
    match axes {
        [Some(first), Some(second)] => row.replace_pair([first, second], [left, right])?,
        [Some(axis), None] => row.replace_domain(axis, left),
        [None, Some(axis)] => row.replace_domain(axis, right),
        [None, None] => (),
    }
    if let Some(output) = fixed {
        joined.push_singleton(row, output)?;
    } else if let Some(plan) = affine {
        joined.push_affine(row, plan)?;
        return Some(true);
    } else if let IntegerPairPartitionOutput::InputAlias(slot) = output {
        joined.push_alias(row, axes[*slot]?)?;
    } else {
        return None;
    }
    Some(false)
}

#[cfg(feature = "internal-checker")]
fn transfer_imported_pair_returns(
    rows: &[IntegerRow], arguments: [ImportedScalarArgument<'_>; 2], types: [&ScalarType; 2], ty: &ScalarType,
    pair: &ProjectedIntegerPair, retained_affine: &mut Option<usize>, import_meter: &mut usize,
) -> Option<IntegerInputs> {
    if pair.caller_axes != [0, 1] || !types.into_iter().all(is_integer_type) { return None; }
    use ImportedScalarArgument::{Axis, Literal};
    let axes = arguments.map(|argument| match argument { Axis(axis) => Some(axis), Literal(_) => None });
    let mut joined = ScalarOutputRows::Bound(IntegerInputs::default());
    let mut uses_affine = retained_affine.is_some();
    let work = retained_affine.as_mut().unwrap_or(import_meter);
    charge_call_work(work, rows.len().saturating_mul(pair.pieces.len().saturating_add(1)))?;
    for row in rows {
        let mut shared_entry = false;
        let affine_link = if let [Some(first), Some(second)] = axes {
            // Intersect a verified product on the actual entry relation,
            // never independently rebind two values from the same row.
            row.charge_link_lookup(work)?;
            let [first,second]=[row.canonical_axis(first),row.canonical_axis(second)];
            shared_entry=first==second;
            row.affine_class(first).and_then(|class|class.between(first,second))
        } else { None };
        let mut matched = false;
        'pieces: for piece in &pair.pieces {
            if piece.anchor != 0 || !piece.orders.is_empty() { return None; }
            let mut cells = [Rc::clone(&piece.inputs[0]), Rc::clone(&piece.inputs[1])];
            for (slot, cell) in cells.iter_mut().enumerate() {
                let comparison = match arguments[slot] {
                    Literal(value) => {
                        charge_call_work(work, cell.interval_count())?;
                        if !cell.contains(value) { continue 'pieces; }
                        if cell.singleton_value().is_none() { *cell = Rc::new(IntegerSet::singleton(value)); }
                        continue;
                    }
                    Axis(axis) => row.get(axis)?,
                };
                charge_call_work(work, comparison.interval_count().saturating_add(cell.interval_count()))?;
                match comparison.intersection(cell) {
                    IntegerIntersection::Unchanged => *cell = Rc::clone(comparison),
                    IntegerIntersection::Empty => continue 'pieces,
                    IntegerIntersection::Changed(values) => *cell = Rc::new(values),
                }
            }
            if shared_entry || affine_link.is_some() {
                charge_call_work(work,cells[0].interval_count().saturating_add(cells[1].interval_count()).saturating_mul(3))?;
                let right=affine_link.as_ref().map(|link|link.apply(&cells[1],true));
                let on_left=match cells[0].intersection(right.as_ref().unwrap_or(&cells[1])) {
                    IntegerIntersection::Empty=>continue 'pieces,
                    IntegerIntersection::Unchanged=>Rc::clone(&cells[0]),
                    IntegerIntersection::Changed(values)=>Rc::new(values),
                };
                let on_right=affine_link.as_ref().map_or_else(||Rc::clone(&on_left),
                    |link|Rc::new(link.apply(&on_left,false)));
                cells=[on_left,on_right];
            }
            uses_affine |= attach_pair_return(row, axes, types, ty, cells, &piece.output, &mut joined, work)?;
            matched = true;
        }
        // Full guarded coverage was established at issuance. Do not silently
        // drop a caller row if its receipt unexpectedly has no overlap.
        if !matched { return None; }
    }
    if uses_affine {
        *retained_affine = Some(*work);
    }
    let ScalarOutputRows::Bound(rows) = joined else { return None; };
    Some(rows)
}

// Both a freshly executed projected call and an authenticated reuse of its
// exact partitions attach returns to the same immutable caller-entry row.
fn transfer_unary_return_partitions(
    rows: &[IntegerRow], axis: usize, entry_type: &ScalarType, ty: &ScalarType, cells: usize,
    pieces: &[IntegerReturnPartition], joined: &mut ScalarOutputRows,
    retained: &mut Option<usize>, import_meter: Option<&mut usize>,
) -> Option<()> {
    let (piece_intervals, depends_on_input, affine) = pieces.iter().try_fold(
        (0usize, false, false), |(sum, depends, affine), piece| Some((
            sum.checked_add(piece.input.interval_count())?,
            depends || !matches!(&piece.output, IntegerPartitionOutput::Singleton(_)),
            affine || matches!(&piece.output, IntegerPartitionOutput::InputAffine(_)),
        )))?;
    if depends_on_input && entry_type != ty {
        return None;
    }
    let row_intervals = rows.iter().try_fold(0usize, |sum, row| sum.checked_add(row[axis].interval_count()))?;
    let comparisons = row_intervals.saturating_mul(pieces.len())
        .saturating_add(piece_intervals.saturating_mul(rows.len()));
    let bounds = if affine { Some(super::typecheck::integer_bounds(ty)?) } else { None };
    if affine || retained.is_some() {
        charge_call_work(retained.get_or_insert(0), comparisons.saturating_add(rows.len().saturating_mul(pieces.len())))?;
    } else {
        let row_copies = rows.len().checked_mul(pieces.len())?.checked_mul(cells)?;
        if let Some(meter) = import_meter {
            let alias_work = rows.iter().fold(0usize, |sum, row| sum.saturating_add(row.equal_axes().len()))
                .saturating_mul(pieces.len());
            let cost = row_copies.saturating_add(comparisons).saturating_add(alias_work);
            charge_call_work(meter, cost)?;
        }
    }
    for row in rows {
        for piece in pieces {
            let narrowed = match row[axis].intersection(&piece.input) {
                IntegerIntersection::Unchanged => None,
                IntegerIntersection::Empty => continue,
                IntegerIntersection::Changed(values) => Some(values),
            };
            let mut plan = None;
            if let Some(work) = retained.as_mut() {
                charge_call_work(work, cells)?;
                if let Some(values) = &narrowed {
                    charge_call_work(work, row.equal_axes().len())?;
                    row.charge_affine_replacement(axis, values.interval_count(), work)?;
                }
                if matches!(&piece.output, IntegerPartitionOutput::InputAlias) {
                    charge_call_work(work, row.equal_axes().len())?;
                }
                if let IntegerPartitionOutput::InputAffine(transform) = &piece.output {
                    let (min, max) = bounds.as_ref()?;
                    let values = narrowed.as_ref().unwrap_or_else(|| row[axis].as_ref());
                    transform.fits(values, min, max)?;
                    plan = Some(row.prepare_affine(axis, values, transform, work)?);
                }
            }
            let mut next = row.clone();
            if let Some(values) = narrowed {
                next.replace_domain(axis, Rc::new(values));
            }
            match &piece.output {
                IntegerPartitionOutput::Singleton(output) => joined.push_singleton(next, Rc::clone(output))?,
                IntegerPartitionOutput::InputAlias => joined.push_alias(next, axis)?,
                IntegerPartitionOutput::InputAffine(_) => joined.push_affine(next, plan?)?,
            }
        }
    }
    Some(())
}

/// Normalize unary child receipts in their caller's pre-write coordinates.
/// The caller decides whether the last coordinate is a local or a temporary.
#[cfg(feature = "internal-checker")]
fn append_unary_history_return(
    histories: &std::cell::RefCell<CallableHistories<'_>>, exact: &IntegerInputs,
    operands: [Option<CallableHistoryOperand<'_>>; 2], result: ActualCallResult,
    ty: &ScalarType, span: wosy_syntax::ByteSpan, roots: &mut IntegerRoots<'_>,
    survivors: &mut IntegerInputs,
) -> Option<()> {
    let mut tracker = histories.borrow_mut();
    let steps = tracker.scalar_return_steps.take()?;
    let (axis, value) = match operands {
        [Some(CallableHistoryOperand::Axis(_, axis)), None] => (Some(axis), None),
        [Some(CallableHistoryOperand::Exact((_, value))), None] => (None, Some(value)),
        _ => return None,
    };
    let ActualCallResult::PartitionedInteger(pieces) = result else { return None; };
    if pieces.len() != steps.len() || (axis.is_none() && pieces.len() > 1) { return None; }
    for (piece, steps) in pieces.into_iter().zip(steps) {
        tracker.charge(1)?;
        let mut work = tracker.work.get();
        let returned = if let Some(axis) = axis {
            let mut joined = ScalarOutputRows::Bound(IntegerInputs::default());
            transfer_unary_return_partitions(&exact.0, axis, roots.axes.get(axis)?.1,
                ty, exact.0.first()?.len().checked_add(1)?, std::slice::from_ref(&piece), &mut joined,
                &mut roots.affine_work, Some(&mut work))?;
            let ScalarOutputRows::Bound(rows) = joined else { return None; };
            rows
        } else {
            let literal = singleton_return_from_partitions(std::slice::from_ref(&piece),
                value?, ty, &mut work)?;
            charge_call_work(&mut work, exact.0.first()?.len())?;
            let mut rows = IntegerInputs(exact.0.clone());
            rows.append_local(IntegerSet::singleton(&literal));
            rows
        };
        let mut propagated=Vec::new();
        for row in returned.0 {
            propagated.extend(row.normalize_orders(&[],&mut work)?.0);
        }
        tracker.work.set(work);
        for mut row in propagated {
            tracker.resume_history(&mut row, &steps)?;
            let returned = tracker.boundary(span, true);
            tracker.append(&mut row, returned);
            survivors.0.push(row);
        }
    }
    Some(())
}

#[cfg(feature = "internal-checker")]
fn singleton_return_from_partitions(
    pieces: &[IntegerReturnPartition], input: &BigInt, ty: &ScalarType, work: &mut usize,
) -> Option<BigInt> {
    let mut returned = None;
    for piece in pieces {
        charge_call_work(work, piece.input.interval_count().saturating_add(1))?;
        if !piece.input.contains(input) { continue; }
        let value = match &piece.output {
            IntegerPartitionOutput::Singleton(output) => output.singleton_value()?.clone(),
            IntegerPartitionOutput::InputAlias => input.clone(),
            IntegerPartitionOutput::InputAffine(transform) => transform.apply_point(input),
        };
        if !super::typecheck::integer_literal_fits_type(&value, ty) { return None; }
        if let Some(prior) = &returned {
            if prior != &value { return None; }
        } else {
            returned = Some(value);
        }
    }
    returned
}

pub(super) struct ExactCallCursor<'a> {
    roots: IntegerRoots<'a>,
    block: IntegerBlockCursor,
    tail: Option<&'a ScalarType>,
    #[cfg(feature = "internal-checker")]
    ordinary_pair_order_complete: bool,
    #[cfg(feature = "internal-checker")]
    allow_empty_scalar_return: bool,
    #[cfg(feature = "internal-checker")]
    tail_call_result: Option<ActualCallResult>,
    #[cfg(feature = "internal-checker")]
    verified_pure_integer_tail: Option<(BigInt, super::ByteSpan)>,
    #[cfg(feature = "internal-checker")]
    contextual_entry: Option<(usize, BigInt)>,
    #[cfg(feature = "internal-checker")]
    named_affine_partition: bool,
    #[cfg(feature = "internal-checker")]
    named_pure_projection_leaf: bool,
    discarded_return: Option<bool>,
    returned: Vec<IntegerReturningPath<'a>>,
    computed_returns: Vec<(usize, ComputedIntegerReturn)>,
    #[cfg(feature = "internal-checker")]
    unary_receipt_history: Vec<usize>,
    return_capture_work: usize,
    projected_slot: Option<usize>,
    projected_pair: Option<[usize; 2]>,
}

impl<'a> ExactCallCursor<'a> {
    #[cfg(feature = "internal-checker")]
    pub(super) fn prepare_pure_integer_tail(&mut self, calls: &FunctionCallSites, arguments: &[&BigInt]) {
        // Use the prepared expression tape for the effect-free scalar
        // leaf; the parent still resumes one real
        // activation, and traces use the original typed output span.
        if self.projected_slot.is_none() && self.projected_pair.is_none() {
            self.verified_pure_integer_tail = self.tail
                .and_then(|expected| exact_pure_integer_tree_return(calls, expected, arguments));
        }
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn allow_snapshot_history(&mut self) {
        self.roots.allow_snapshot_history = true;
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn returns_startup_bool(&self) -> bool { self.tail == Some(&ScalarType::Bool) }

    #[cfg(feature = "internal-checker")]
    pub(super) fn track_startup_path(
        &mut self, source: &'a wosy_syntax::SourceIdentity,
        trace: Rc<std::cell::RefCell<super::checker_project::failure_search::StartUpSearch>>,
        allow_exact_bool: bool,
    ) -> Option<()> {
        if self.roots.startup_trace.is_some()
            || self.tail.is_some_and(|ty| !(is_integer_type(ty) || (allow_exact_bool && *ty == ScalarType::Bool)))
            || (self.projected_slot.is_some() && !self.roots.linked_access_body)
            || self.projected_pair.is_some()
        { return None; }
        self.roots.startup_trace = Some((source, trace));
        Some(())
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn allow_empty_scalar_return(&mut self) {
        debug_assert!(self.projected_slot.is_none() && self.projected_pair.is_none());
        self.allow_empty_scalar_return = self.tail.is_some_and(|ty| is_integer_type(ty) || *ty == ScalarType::Bool);
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn allow_empty_projected_integer(&mut self) -> Option<()> {
        if self.projected_slot != Some(0) || self.projected_pair.is_some() || !self.tail.is_some_and(is_integer_type) {
            return None;
        }
        self.allow_empty_scalar_return = true;
        self.roots.projected_narrow_integer = true;
        Some(())
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn allow_projected_scalar_local_write(&mut self) -> Option<()> {
        if self.projected_slot != Some(0) || self.projected_pair.is_some() || !self.tail.is_some_and(is_integer_type) {
            return None;
        }
        self.roots.projected_scalar_local_write = true;
        Some(())
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn restrict_returning_writes_to_direct_locals(&mut self) {
        debug_assert!(self.projected_slot.is_none() && self.projected_pair.is_none());
        debug_assert!(self.tail.is_some_and(is_integer_type));
        self.roots.exact_returning_local_writes = true;
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn allow_scoped_exact_counter_amount(&mut self) {
        debug_assert!(self.tail.is_none() && self.projected_slot.is_none() && self.projected_pair.is_none());
        self.roots.allow_exact_contextual_counter_argument=true;
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn allow_exact_contextual_bool(&mut self) {
        debug_assert!(self.tail.is_none() && self.projected_slot.is_none() && self.projected_pair.is_none());
        self.roots.allow_exact_contextual_bool = true;
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn allow_real_integer_tail_call(&mut self) {
        debug_assert!(self.tail.is_some_and(is_integer_type)
            && self.projected_slot.is_none() && self.projected_pair.is_none());
        self.roots.allow_real_integer_tail_call = true;
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn discards_symbolic_integer_return(&self) -> bool {
        self.tail.is_some_and(is_integer_type) && self.discarded_return == Some(false)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn allow_symbolic_contextual_bool(&mut self) {
        debug_assert!(self.projected_slot.is_none() && self.projected_pair.is_none());
        self.roots.allow_symbolic_contextual_bool = true;
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn allow_extended_scalar_locals(&mut self) {
        debug_assert!(self.projected_slot.is_none() && self.projected_pair.is_none());
        self.roots.allow_extended_scalar_locals = true;
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn allow_named_exact_bool_parameters(&mut self) -> Option<()> {
        if self.projected_slot.is_some() || self.projected_pair.is_some() { return None; }
        for (axis, (_, ty)) in self.roots.axes.iter().enumerate() {
            if **ty == ScalarType::Bool {
                bool_result_lane(self.block.path.singleton_at(axis)?)?;
                self.roots.named_exact_bool = true;
            }
        }
        Some(())
    }

    pub(super) fn new(calls: &'a FunctionCallSites, exact: &[&BigInt], expected: &ScalarType) -> Option<Self> {
        #[allow(unused_mut)]
        let mut cursor = Self::with_row(calls, expected, exact_integer_entry_row(exact), None)?;
        #[cfg(feature = "internal-checker")]
        if calls.structure.has_ordinary_predicates() {
            // The actual tuple is already present on entry; lexical
            // comparisons must use that same frame and its normal predicate
            // partition, not require a separate proof/observation profile.
            cursor.roots.ordinary_comparison_work = Some(0);
        }
        Some(cursor)
    }

    pub(super) fn arbitrary_root(calls: &'a FunctionCallSites, expected: &ScalarType) -> Option<Self> {
        if !matches!(*expected, ScalarType::Unit | ScalarType::Bool) && !is_integer_type(expected) { return None; }
        let row = calls.boundary.parameters.iter()
            .map(|parameter| ordinary_parameter_set(&parameter.ty, true).map(Rc::new))
            .collect::<Option<IntegerRow>>()?;
        let mut cursor = Self::with_row(calls, expected, row, None)?;
        #[cfg(feature = "internal-checker")]
        if is_integer_type(expected) && super::checker_project::closed_pure_pair_order_scalar(calls) {
            cursor.roots.ordinary_comparison_work=Some(0);
            cursor.block.path.0.first_mut()?.allow_wide_order=true;
        }
        // Check typed output on all reached paths, but an uncalled root
        // has no caller to receive its value or an issued summary.
        if *expected != ScalarType::Unit { cursor.discarded_return = Some(false); }
        Some(cursor)
    }

    pub(super) fn projected(calls: &'a FunctionCallSites, values: Rc<IntegerSet>, expected: &ScalarType) -> Option<Self> {
        Self::with_row(calls, expected, IntegerRow::new(vec![values]), Some(0))
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn projected_coincident(
        calls: &'a FunctionCallSites, values: Rc<IntegerSet>, expected: &ScalarType,
    ) -> Option<Self> {
        let parameters = &calls.boundary.parameters;
        let first = parameters.first()?;
        if parameters.len() < 2 || !is_integer_type(&first.ty)
            || parameters.iter().any(|entry| entry.ty != first.ty)
        {
            return None;
        }
        let mut row = IntegerRow::new(vec![Rc::clone(&values)]);
        for _ in 1..parameters.len() { row.append_alias(0, Rc::clone(&values)); }
        Self::with_row(calls, expected, row, Some(0))
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn independent_product(calls: &'a FunctionCallSites, inputs: &[Rc<IntegerSet>], expected: &ScalarType) -> Option<Self> {
        let mut cursor = Self::with_row(calls, expected, IntegerRow::new(inputs.to_vec()), None)?;
        cursor.roots.independent_product = Some(inputs.to_vec());
        if *expected==ScalarType::Bool || calls.boundary.parameters.iter().any(|p|p.ty==ScalarType::Bool) {
            cursor.roots.ordinary_comparison_work=Some(0);
        }
        cursor.named_pure_projection_leaf = true;
        Some(cursor)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn observes_named_affine_partitions(&self) -> bool {
        self.named_affine_partition
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn observe_named_affine_partitions(&mut self, pure_projection_leaf: bool) -> Option<()> {
        if self.projected_slot != Some(0) || self.projected_pair.is_some() || !self.tail.is_some_and(is_integer_type) {
            return None;
        }
        self.named_affine_partition = true;
        self.named_pure_projection_leaf = pure_projection_leaf;
        Some(())
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn named_pair_root(
        calls: &'a FunctionCallSites, expected: &ScalarType, inputs: [IntegerSet; 2], bool_axis: Option<usize>,
    ) -> Option<Self> {
        let cells = inputs.map(Rc::new);
        let rows = if let Some(axis) = bool_axis {
            // Encode categorical false/true with separate singleton rows;
            // a numeric interval never represents an admitted Bool tag.
            let mut rows = Vec::with_capacity(2);
            for lane in [false, true] {
                let mut inputs = cells.clone();
                *inputs.get_mut(axis)? = Rc::new(IntegerSet::singleton(&BigInt::from(u8::from(lane))));
                rows.push(IntegerRow::new(Vec::from(inputs)));
            }
            rows
        } else {
            vec![IntegerRow::new(Vec::from(cells))]
        };
        let mut cursor = Self::with_rows(calls, expected, IntegerInputs(rows), None, Some([0, 1]))?;
        cursor.require_named_pair_rectangles(false, bool_axis)?;
        Some(cursor)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn require_named_pair_rectangles(&mut self, pure_projection_leaf: bool, bool_axis: Option<usize>) -> Option<()> {
        if self.projected_pair.is_none() || self.projected_slot.is_some() || !self.tail.is_some_and(is_integer_type) {
            return None;
        }
        if let Some(axis) = bool_axis {
            if axis >= 2 || *self.roots.axes.get(axis)?.1 != ScalarType::Bool
                || !is_integer_type(self.roots.axes.get(1 - axis)?.1) || pure_projection_leaf
            {
                return None;
            }
            self.roots.named_exact_bool = true;
        }
        for row in &self.block.path.0 {
            row.require_named_pair_entry(bool_axis, &mut self.return_capture_work)?;
        }
        self.roots.named_pair_rectangles = true;
        self.roots.named_pair_bool_axis = bool_axis;
        self.named_pure_projection_leaf = pure_projection_leaf;
        Some(())
    }

    pub(super) fn projected_arguments(
        calls: &'a FunctionCallSites, values: Rc<IntegerSet>, argument: &ProjectedIntegerArgument<'_>, expected: &ScalarType,
    ) -> Option<Self> {
        let row = match (argument.slot, argument.companion) {
            (0, ProjectedCompanion::Unary) => IntegerRow::new(vec![values]),
            (0, ProjectedCompanion::Fixed((_, value))) => IntegerRow::new(vec![values, Rc::new(IntegerSet::singleton(value))]),
            (1, ProjectedCompanion::Fixed((_, value))) => IntegerRow::new(vec![Rc::new(IntegerSet::singleton(value)), values]),
            (0, ProjectedCompanion::Equal) => {
                let mut row = IntegerRow::new(vec![Rc::clone(&values)]);
                row.append_alias(0, values);
                row
            }
            _ => return None,
        };
        Self::with_row(calls, expected, row, Some(argument.slot))
    }

    pub(super) fn projected_pair(
        calls: &'a FunctionCallSites, argument: &mut ProjectedIntegerArgument<'_>, other: usize, expected: &ScalarType,
    ) -> Option<Self> {
        let axes = [argument.caller_axis, other];
        let (rows, seeded_affine) = argument.pair_projection_rows(axes)?;
        let mut child = Self::with_rows(calls, expected, rows, None, Some(axes))?;
        if seeded_affine { child.roots.affine_work = Some(0); }
        Some(child)
    }

    fn with_row(calls: &'a FunctionCallSites, expected: &ScalarType, row: IntegerRow, projected_slot: Option<usize>) -> Option<Self> {
        Self::with_rows(calls, expected, IntegerInputs(vec![row]), projected_slot, None)
    }

    fn with_rows(
        calls: &'a FunctionCallSites, expected: &ScalarType, rows: IntegerInputs,
        projected_slot: Option<usize>, projected_pair: Option<[usize; 2]>,
    ) -> Option<Self> {
        let tail = if *expected == ScalarType::Unit { None } else {
            Some(ordinary_tail_type(calls, true).filter(|tail| *tail == expected)?)
        };
        let boundary = &calls.boundary;
        let bindings = boundary.checker_parameter_bindings.as_deref()?;
        let parameters = boundary.parameters.len();
        if bindings.len() != parameters || rows.0.iter().any(|row| row.len() != parameters) {
            return None;
        }
        let mut roots = IntegerRoots {
            parameters, projected_entry_axis: projected_slot, unit_pair_work: projected_pair.map(|_| 0),
            ..IntegerRoots::default()
        };
        for (binding, parameter) in bindings.iter().zip(&boundary.parameters) {
            roots.add(binding, &parameter.ty);
        }
        #[cfg(feature = "internal-checker")]
        let rows=if tail.is_none() && projected_slot.is_none() && projected_pair.is_none()
            && super::checker_project::closed_ordinary_linear_writes(calls)
        {
            let mut rows=rows;
            roots.prepare_original_parameter_places(calls,&mut rows)?;
            rows
        } else {rows};
        let block = IntegerBlockCursor::new(calls.structure.root, roots.axes.len(), rows);
        Some(Self { roots, block, tail,
            #[cfg(feature = "internal-checker")]
            allow_empty_scalar_return: false,
            #[cfg(feature = "internal-checker")]
            tail_call_result: None,
            #[cfg(feature = "internal-checker")]
            verified_pure_integer_tail: None,
            #[cfg(feature = "internal-checker")]
            contextual_entry: None,
            #[cfg(feature = "internal-checker")]
            named_affine_partition: false,
            #[cfg(feature = "internal-checker")]
            named_pure_projection_leaf: false,
            discarded_return: None, returned: Vec::new(), computed_returns: Vec::new(),
            #[cfg(feature = "internal-checker")]
            ordinary_pair_order_complete:false,
            #[cfg(feature = "internal-checker")]
            unary_receipt_history: Vec::new(),
            return_capture_work: 0, projected_slot, projected_pair })
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn contextual_singleton(&self, binding: &ReferenceBindingId, ty: &ScalarType) -> Option<&BigInt> {
        let (axis, active_ty) = self.roots.lookup(binding)?;
        let [row] = self.block.path.0.as_slice() else { return None; };
        if active_ty != ty || row.affine.is_some() { return None; }
        row.get(axis)?.singleton_value()
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn enter_contextual_unit(
        &mut self, binding: &'a ReferenceBindingId, ty: &'a ScalarType, entry: BigInt, guarded_resource: bool,
    ) -> Option<()> {
        let axis = self.roots.axes.len();
        if axis > 1 || axis != self.roots.parameters || self.tail.is_some() || self.contextual_entry.is_some()
            || self.projected_slot.is_some() || self.projected_pair.is_some() || !is_integer_type(ty)
            || !super::typecheck::integer_literal_fits_type(&entry, ty)
        {
            return None;
        }
        let [row] = self.block.path.0.as_slice() else { return None; };
        if row.len() != axis || row.affine.is_some() || row.entry.is_some()
            || (axis == 1 && row.get(0)?.singleton_value().is_none()) { return None; }
        self.block.path.append_local(IntegerSet::singleton(&entry));
        self.roots.add(binding, ty);
        self.block.depth = self.roots.axes.len();
        self.contextual_entry = Some((axis, entry));
        self.roots.allow_exact_contextual_counter_argument = axis == 1;
        self.roots.allow_exact_contextual_resource_guard = axis == 1 && guarded_resource;
        Some(())
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn resume_exact_local_update(
        &mut self, binding: &ReferenceBindingId, ty: &ScalarType, entry: BigInt, exit: BigInt,
    ) -> Option<()> {
        self.resume_exact_local_updates(std::iter::once(LocalPointeeTransition {
            binding: binding.clone(), ty: ty.clone(), entry, exit,
        }))
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn resume_exact_local_updates(
        &mut self, updates: impl ExactSizeIterator<Item = LocalPointeeTransition>,
    ) -> Option<()> {
        let count = updates.len();
        if count == 0 { return None; }
        let mut pending = Vec::with_capacity(count);
        let mut seen = HashSet::with_capacity(count);
        // Authenticate every entry before any cell is changed.
        for update in updates {
            if self.contextual_singleton(&update.binding, &update.ty)? != &update.entry
                || !super::typecheck::integer_literal_fits_type(&update.exit, &update.ty)
            {
                return None;
            }
            let axis = self.roots.lookup(&update.binding)?.0;
            if !seen.insert(axis) { return None; }
            pending.push((axis, (update.entry != update.exit).then_some(update.exit)));
        }
        let charges = pending.iter().filter(|(_, exit)| exit.is_some()).count();
        if charges > 0 {
            self.roots.ordinary_local_work.get_or_insert(0);
            self.block.path.charge_local_alias_work(&mut self.roots.ordinary_local_work, charges.checked_mul(2)?)?;
            let [row] = self.block.path.0.as_mut_slice() else { return None; };
            for (axis, exit) in pending {
                if let Some(exit) = exit { row.overwrite(axis, Rc::new(IntegerSet::singleton(&exit)), false); }
            }
        }
        Some(())
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn exact_callback_integer<'borrow>(
        &'borrow self, calls: &'borrow FunctionCallSites, call: OccurrenceOrdinal,
    ) -> Option<ExactIntegerArgument<'borrow>> {
        match nested_integer_operand(calls, call, 1, &self.roots, &self.block.path, false, None)? {
            NestedIntegerOperand::Exact(argument) => Some(argument),
            NestedIntegerOperand::Axis(..) => None,
        }
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn exact_integer_call_tuple(
        &self, calls: &FunctionCallSites, site: OccurrenceOrdinal, parameters: &[ScalarType],
    ) -> Option<Vec<BigInt>> {
        let [row] = self.block.path.0.as_slice() else { return None; };
        let mut stack=Vec::new();
        parameters.iter().enumerate().map(|(slot,ty)| {
            let (argument,resolved_ty)=checked_scalar_call_argument_at(&calls.structure,site,slot,false,false)?;
            if ty!=resolved_ty { return None; }
            let tape=exact_integer_tree(calls,&self.roots,argument,resolved_ty)?;
            run_exact_integer_tree(&tape,row,&mut stack)
        }).collect()
    }

    pub(super) fn arguments<'borrow>(
        &'borrow mut self, calls: &'borrow FunctionCallSites, call: OccurrenceOrdinal, parameters: usize,
        collect: bool, project: bool, project_pair: bool, project_independent: bool, allow_bool: bool,
    ) -> Option<NestedIntegerArgument<'borrow>> {
        let mut work = self.roots.affine_work;
        let ordinary_arguments = {
            #[cfg(feature = "internal-checker")]
            if let Some(receipt) = calls.structure.checker_ordinary_directive_calls.get(&call) {
                let signature = calls.structure.checker_directives.get(&call)?.call_signature.as_ref()?;
                Some(ordinary_directive_arguments(&receipt.operands, &signature.parameters, &self.roots,
                    &self.block.path, project, project_pair, work.as_mut())?)
            } else { None }
            #[cfg(not(feature = "internal-checker"))]
            { None }
        };
        let mut argument = if let Some(arguments) = ordinary_arguments {
            arguments
        } else if collect && parameters == 2 {
            nested_pair_argument(calls, call, &self.roots, &self.block.path,
                project_pair, project_pair, project_independent, allow_bool, work.as_mut())?
        } else {
            actual_nested_argument(calls, call, &self.roots, &self.block.path, project, allow_bool, work.as_mut())
        };
        self.roots.affine_work = work;
        if let Some(work) = &mut self.roots.affine_work {
            match &mut argument {
                NestedIntegerArgument::Projected(projection) if project_pair =>
                    projection.affine_work = Some(work),
                NestedIntegerArgument::Single(Some(_)) | NestedIntegerArgument::Pair(..) => {}
                NestedIntegerArgument::Single(None) if parameters == 0 => {}
                _ if self.block.path.0.iter().any(|row| row.affine.is_some()) => return None,
                _ => {}
            }
        }
        Some(argument)
    }

    fn scalar_output_rows(&self, binding: Option<&'a ReferenceBindingId>, ty: &ScalarType) -> Option<ScalarOutputRows> {
        if binding.is_some() { return Some(ScalarOutputRows::Bound(IntegerInputs::default())); }
        #[cfg(feature = "internal-checker")]
        {
            let guard = self.block.guard.as_ref()?;
            if *ty != ScalarType::Bool || guard.next.is_some() || guard.returned.is_some() { return None; }
            Some(ScalarOutputRows::Guard {
                lanes: [IntegerInputs::default(), IntegerInputs::default()],
                work: self.roots.ordinary_comparison_work?,
            })
        }
        #[cfg(not(feature = "internal-checker"))]
        { let _ = ty; None }
    }

    fn finish_scalar_rows(
        &mut self, joined: ScalarOutputRows, binding: Option<&'a ReferenceBindingId>, ty: &'a ScalarType,
    ) -> Option<()> {
        match joined {
            ScalarOutputRows::Bound(rows) => {
                self.roots.add(binding?, ty);
                self.block.path = rows;
            }
            #[cfg(feature = "internal-checker")]
            ScalarOutputRows::Guard { lanes, work } => {
                self.block.path = IntegerInputs::default();
                self.block.guard.as_mut()?.returned = Some(lanes);
                self.roots.ordinary_comparison_work = Some(work);
            }
        }
        Some(())
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn use_linked_checked_reads(&mut self) {
        self.roots.linked_checked_reads = true;
        self.roots.allow_snapshot_history = true;
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn mark_linked_access_body(&mut self) {
        self.roots.linked_access_body = true;
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn checked_read_arguments(
        &self, calls: &FunctionCallSites, place: OccurrenceOrdinal, read: OccurrenceOrdinal,
    ) -> Option<(usize, Rc<IntegerSet>, BigInt)> {
        use super::reference::CheckedAccessOperands;
        if self.roots.checked_read_resume != Some(CheckedReadResume::Pending { place, read }) {
            return None;
        }
        let (index_binding, extent) = match calls.checked_access_operands(place)? {
            CheckedAccessOperands::FixedIndex { base, index, extent } => {
                let shape = calls.fixed_index_read_shape(read)?;
                if (shape.place, shape.base, shape.index) != (place, base, index) { return None; }
                (shape.index_binding, BigInt::from(extent))
            }
            CheckedAccessOperands::RuntimeIndex { .. } => {
                let (read_place, owner, index) = calls.runtime_index_read_shape(read)?;
                if read_place != place { return None; }
                let extent_at = |row: &IntegerRow| row.runtime_array_extents.as_ref()?.get(owner)?
                    .values(row)?.singleton_value().cloned();
                let (first, remaining) = self.block.path.0.split_first()?;
                let extent = extent_at(first)?;
                if remaining.iter().any(|row| extent_at(row).as_ref() != Some(&extent)) { return None; }
                (index, extent)
            }
            CheckedAccessOperands::NonNull { .. } => return None,
        };
        let (axis, ty) = self.roots.lookup(index_binding)?;
        if *ty != ScalarType::U64 || self.block.path.0.iter().any(|row| row.affine.is_some() || row.has_closed_radix()) { return None; }
        Some((axis, self.block.path.project_axis(axis)?, extent))
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn linked_fixed_index(calls: &'a FunctionCallSites, index: Rc<IntegerSet>, extent: &BigInt) -> Option<Self> {
        let mut cursor = if let Some(value) = index.singleton_value() {
            Self::new(calls, &[value, extent], &ScalarType::Unit)?
        } else {
            let row = IntegerRow::new(vec![index, Rc::new(IntegerSet::singleton(extent))]);
            Self::with_row(calls, &ScalarType::Unit, row, Some(0))?
        };
        cursor.roots.ordinary_comparison_work = Some(0);
        cursor.mark_linked_access_body();
        Some(cursor)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn pending_lexical_result_group(
        &self, calls: &'a FunctionCallSites, effect: ExactCallEffect<'a>,
    ) -> Option<&'a super::reference::CheckerIntegerCallGroup> {
        let ExactCallEffect::Scalar { call, binding: Some(first), ty } = effect else { return None; };
        let group = calls.structure.checker_integer_call_groups
            .get(&(self.block.block, self.block.next.checked_sub(1)?))?;
        let (binding, slot_ty) = group.bindings.first()?;
        (group.call == call && binding == first && slot_ty == ty).then_some(group)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn apply_grouped_requirement_call(
        &mut self, caller: &'a FunctionCallSites, callee: &'a FunctionCallSites,
        group: &'a super::reference::CheckerIntegerCallGroup, signature: &CheckedCallSignature,
        startup: Option<(&'a wosy_syntax::SourceIdentity, super::checker_project::failure_search::SharedStartupTrace)>,
        sink: &mut dyn FnMut(IntegerCheckFailure<'a>),
    ) -> Option<bool> {
        let reached = projected_history_cursor::resume_grouped_requirements(
            caller,callee,group,signature,&mut self.roots,&mut self.block,None,startup,sink)?;
        self.roots.reached_obligation |= reached;
        Some(!self.block.path.is_unreachable())
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn apply_observed_grouped_call(
        &mut self,caller:&FunctionCallSites,callee:&FunctionCallSites,
        group:&'a super::reference::CheckerIntegerCallGroup,signature:&CheckedCallSignature,
        execute:&mut dyn FnMut(&[&BigInt])->Option<Option<Vec<BigInt>>>,
    ) -> Option<bool> {
        projected_history_cursor::resume_observed_grouped_call(caller,callee,group,signature,
            &mut self.roots,&mut self.block,execute)
    }

    #[cfg(feature = "internal-checker")]
    pub(super) fn apply_plain_lexical_result_group(
        &mut self, caller: &'a FunctionCallSites, callee: &FunctionCallSites,
        group: &'a super::reference::CheckerIntegerCallGroup, signature: &CheckedCallSignature,
    ) -> Option<Vec<(super::ByteSpan,bool)>> {
        projected_history_cursor::resume_plain_result_group(
            caller, callee, group, signature, &mut self.roots, &mut self.block, None,
        )
    }

    pub(super) fn resume(&mut self, effect: ExactCallEffect<'a>, caller_axis: Option<usize>, result: ActualCallResult) -> Option<()> {
        #[cfg(feature = "internal-checker")]
        if matches!(self.block.assignment_call, Some(PendingAssignmentCall::Parallel(_))) {
            let PendingAssignmentCall::Parallel(mut pending) = self.block.assignment_call.take()? else {
                return None;
            };
            let ExactCallEffect::Scalar { call, binding: Some(destination), ty } = effect else { return None; };
            let &(occurrence, destination_axis) = pending.calls.get(pending.next)?;
            if call != occurrence || self.roots.lookup(destination)? != (destination_axis, ty)
                || pending.changes.len() != self.roots.axes.len()
            {
                return None;
            }
            let width = self.roots.axes.len();
            let columns = width.checked_add(pending.temporary)?;
            if self.block.path.0.iter().any(|row| row.len() != columns) { return None; }
            match result {
                ActualCallResult::Integer(value) => {
                    let (min, max) = super::typecheck::integer_bounds(ty)?;
                    if value < min || value > max { return None; }
                    pending.changes[destination_axis] =
                        Some(ParallelScalarSource::Literal(Rc::new(IntegerSet::singleton(&value))));
                }
                ActualCallResult::PartitionedInteger(pieces) => {
                    let axis = caller_axis?;
                    // All returned values remain private until every RHS has
                    // completed. Charge each carried temporary column as well.
                    let mut retained = Some(self.roots.affine_work.unwrap_or_default());
                    let mut output = ScalarOutputRows::Bound(IntegerInputs::default());
                    transfer_unary_return_partitions(&self.block.path.0, axis,
                        self.roots.axes.get(axis)?.1, ty, columns.checked_add(1)?,
                        &pieces, &mut output, &mut retained, None)?;
                    self.roots.affine_work = retained;
                    let ScalarOutputRows::Bound(rows) = output else { return None; };
                    pending.changes[destination_axis] = Some(ParallelScalarSource::Copy(columns));
                    pending.temporary = pending.temporary.checked_add(1)?;
                    self.block.path = rows;
                }
                ActualCallResult::EmptyScalar => {
                    self.block.path = IntegerInputs::default();
                    return Some(());
                }
                _ => return None,
            }
            if self.block.path.is_unreachable() { return Some(()); }
            pending.next = pending.next.checked_add(1)?;
            if pending.next < pending.calls.len() {
                self.block.assignment_call = Some(PendingAssignmentCall::Parallel(pending));
                return Some(());
            }
            let work = self.roots.ordinary_local_work.get_or_insert(0);
            self.block.path = std::mem::take(&mut self.block.path)
                .parallel_overwrite_with_temporary(&pending.changes, pending.temporary, work)?;
            return Some(());
        }
        match (effect, result) {
            #[cfg(feature = "internal-checker")]
            (ExactCallEffect::AssignmentScalar { call, ty }, result) => {
                let PendingAssignmentCall::Exact(pending) = self.block.assignment_call.as_mut()? else { return None; };
                let (axis, expected_call) = pending.assignment.next()?;
                if caller_axis.is_some() || pending.ready || pending.occurrence != call || expected_call != call
                    || self.roots.axes.get(axis)?.1 != ty || !is_integer_type(ty)
                {
                    return None;
                }
                match result {
                    ActualCallResult::Integer(value) => {
                        let (min, max) = super::typecheck::integer_bounds(ty)?;
                        if value < min || value > max { return None; }
                        pending.assignment.evaluated.push((axis, Rc::new(IntegerSet::singleton(&value))));
                    }
                    ActualCallResult::EmptyScalar => self.block.path = IntegerInputs::default(),
                    _ => return None,
                }
                pending.ready = true;
            }
            #[cfg(feature = "internal-checker")]
            (ExactCallEffect::CheckedArrayRead { place, read }, result) => {
                let axis = caller_axis?;
                if self.roots.checked_read_resume != Some(CheckedReadResume::Pending { place, read }) {
                    return None;
                }
                match result {
                    ActualCallResult::Unit => {}
                    ActualCallResult::ProjectedUnit(survivors) => {
                        self.block.path.restrict_axis(axis, &survivors);
                    }
                    ActualCallResult::EmptyUnit => {
                        self.roots.checked_read_resume = None;
                        self.block.path = IntegerInputs::default();
                        return Some(());
                    }
                    _ => return None,
                }
                self.roots.checked_read_resume = Some(CheckedReadResume::Returned { place, read });
            }
            #[cfg(feature = "internal-checker")]
            (ExactCallEffect::TailInteger { ty, .. }, ActualCallResult::PartitionedInteger(pieces))
                if caller_axis.is_some() && self.tail == Some(ty) && self.roots.allow_real_integer_tail_call
                    && self.discards_symbolic_integer_return() && self.tail_call_result.is_none()
                    && !pieces.is_empty() =>
            {
                self.tail_call_result = Some(ActualCallResult::Unit);
            }
            #[cfg(feature = "internal-checker")]
            (ExactCallEffect::TailInteger { ty, .. }, result @ (ActualCallResult::Integer(_) | ActualCallResult::EmptyScalar)) => {
                if caller_axis.is_some() || self.tail != Some(ty) || !self.roots.allow_real_integer_tail_call
                    || self.tail_call_result.is_some()
                {
                    return None;
                }
                self.tail_call_result = Some(result);
            }
            (ExactCallEffect::Unit(_), ActualCallResult::Unit) => {}
            (ExactCallEffect::Unit(_), ActualCallResult::EmptyUnit) => self.block.path = IntegerInputs::default(),
            #[cfg(feature = "internal-checker")]
            (ExactCallEffect::Scalar { binding: Some(_), ty, .. }, ActualCallResult::EmptyScalar) if is_integer_type(ty) || *ty == ScalarType::Bool =>
                self.block.path = IntegerInputs::default(),
            (ExactCallEffect::Scalar { binding, ty, .. }, ActualCallResult::Integer(value)) => {
                if let Some(binding) = binding {
                    self.roots.add(binding, ty);
                    self.block.path.append_local(IntegerSet::singleton(&value));
                } else {
                    #[cfg(feature = "internal-checker")]
                    {
                        let ScalarOutputRows::Guard { mut lanes, mut work } = self.scalar_output_rows(binding, ty)?
                            else { return None; };
                        let lane = bool_result_lane(&value)?;
                        charge_call_work(&mut work, 1)?;
                        lanes[lane] = std::mem::take(&mut self.block.path);
                        self.finish_scalar_rows(ScalarOutputRows::Guard { lanes, work }, binding, ty)?;
                    }
                    #[cfg(not(feature = "internal-checker"))]
                    return None;
                }
            }
            (ExactCallEffect::Unit(_), ActualCallResult::ProjectedUnit(survivors)) => {
                let axis = caller_axis?;
                if let Some(work) = &mut self.roots.affine_work {
                    let survivor_intervals = survivors.interval_count();
                    for row in &self.block.path.0 {
                        let comparisons = row[axis].interval_count().saturating_add(survivor_intervals);
                        *work = work.saturating_add(comparisons).saturating_add(row.equal_axes().len()).saturating_add(1);
                        row.charge_affine_replacement(axis, comparisons, work)?;
                    }
                }
                #[cfg(feature = "internal-checker")]
                self.block.path.charge_local_alias_work(&mut self.roots.ordinary_local_work, 1)?;
                self.block.path.restrict_axis(axis, &survivors);
            }
            (ExactCallEffect::Unit(_), ActualCallResult::ProjectedUnitPair(projected)) => {
                let original = &self.block.path.0;
                let mut work = self.roots.affine_work.unwrap_or(0);
                for survivor in &projected.survivors.0 {
                    let index = survivor.projected_from.checked_sub(1)?;
                    let row = original.get(index)?;
                    work = work.saturating_add(row.len()).saturating_add(2usize.saturating_mul(row.equal_axes().len()))
                        .saturating_add(survivor[0].interval_count()).saturating_add(survivor[1].interval_count());
                    row.charge_affine_pair(projected.caller_axes,
                        [survivor[0].interval_count(), survivor[1].interval_count()], &mut work)?;
                }
                if let Some(retained) = &mut self.roots.affine_work { *retained = work; }
                self.block.path.0 = projected.survivors.0.iter().map(|survivor| {
                    let mut row = original.get(survivor.projected_from.checked_sub(1)?)?.clone();
                    row.replace_pair(projected.caller_axes, [Rc::clone(&survivor[0]), Rc::clone(&survivor[1])])?;
                    Some(row)
                }).collect::<Option<Vec<_>>>()?;
            }
            (ExactCallEffect::Scalar { binding, ty, .. }, ActualCallResult::PartitionedIntegerPair(projected)) => {
                let original = &self.block.path.0;
                let mut work = self.roots.affine_work.unwrap_or(0);
                let mut uses_affine = self.roots.affine_work.is_some();
                let mut joined = self.scalar_output_rows(binding, ty)?;
                let [first, second] = projected.caller_axes;
                let types = [self.roots.axes.get(first)?.1, self.roots.axes.get(second)?.1];
                let axes = [Some(first), Some(second)];
                for piece in projected.pieces {
                    let index = piece.anchor.checked_sub(1)?;
                    let row = original.get(index)?;
                    uses_affine |= attach_pair_return(row, axes, types, ty, piece.inputs, &piece.output, &mut joined, &mut work)?;
                }
                if uses_affine { self.roots.affine_work = Some(work); }
                self.finish_scalar_rows(joined, binding, ty)?;
            }
            (ExactCallEffect::Scalar { binding, ty, .. }, ActualCallResult::PartitionedInteger(pieces)) => {
                let axis = caller_axis?;
                let mut retained = self.roots.affine_work;
                let mut joined = self.scalar_output_rows(binding, ty)?;
                transfer_unary_return_partitions(&self.block.path.0, axis, self.roots.axes.get(axis)?.1, ty,
                    self.roots.axes.len().checked_add(1)?, &pieces, &mut joined, &mut retained, None)?;
                self.roots.affine_work = retained;
                self.finish_scalar_rows(joined, binding, ty)?;
            }
            _ => return None,
        }
        Some(())
    }

    pub(super) fn advance<const COLLECT: bool>(
        &mut self,
        calls: &'a FunctionCallSites,
        mut handle_call: Option<&mut ActualCallHandler<'a, '_>>,
        allow_contextual_local_transfers: bool,
        suspend_integer: bool,
        allow_ordinary_computed_returns: bool,
        allow_ordinary_integer_locals: bool,
        sink: &mut dyn FnMut(IntegerCheckFailure<'a>),
    ) -> Option<ExactCallProgress<'a>> {
        #[cfg(feature = "internal-checker")]
        if let Some(result) = self.tail_call_result.take() {
            return Some(ExactCallProgress::Done { active: self.roots.reached_obligation, result });
        }
        #[cfg(feature = "internal-checker")]
        if let Some((value, span)) = self.verified_pure_integer_tail.take() {
            if let Some((source, trace)) = &self.roots.startup_trace {
                trace.try_borrow_mut().ok()?.append(super::checker_project::failure_search::PathStep::Output(
                    wosy_syntax::SourceSpan::new((*source).clone(), span)))?;
            }
            return Some(ExactCallProgress::Done { active: false, result: ActualCallResult::Integer(value) });
        }
        #[cfg(feature = "internal-checker")]
        {
            self.roots.allow_ordinary_integer_locals = allow_ordinary_integer_locals
                && (!calls.structure.checker_ordinary_scalar_locals.is_empty()
                    || calls.structure.checker_has_exact_nested_integer_local
                    || !calls.structure.checker_integer_call_groups.is_empty());
            self.roots.allow_ordinary_affine_overwrites = allow_ordinary_integer_locals;
            self.roots.allow_ordinary_contextual_places =
                allow_ordinary_integer_locals && calls.structure.has_ordinary_contextual_places();
            if allow_ordinary_integer_locals && calls.structure.has_ordinary_predicates() {
                self.roots.ordinary_comparison_work.get_or_insert(0);
            }
        }
        #[cfg(not(feature = "internal-checker"))]
        let _ = allow_ordinary_integer_locals;
        if self.tail == Some(&ScalarType::Bool) && !allow_ordinary_integer_locals { return None; }
        let mut failures = IntegerFailureCollection {
            continuation: IntegerRequirementContinuation::Empty,
            projected: None, allow_projected_calls: false, allow_contextual_local_transfers, sink,
        };
        let mut imports: &mut [Option<ImportedLocal<'a>>] = &mut [];
        let returns = (self.tail.is_some() && self.discarded_return.is_none()).then_some(&mut self.returned);
        #[cfg(feature = "internal-checker")]
        let (allow_ordinary_computed_returns, serialize_affine) = (
            allow_ordinary_computed_returns || self.named_pure_projection_leaf,
            allow_ordinary_computed_returns || self.named_affine_partition || self.roots.named_pair_rectangles,
        );
        #[cfg(not(feature = "internal-checker"))]
        let serialize_affine = allow_ordinary_computed_returns;
        let projected_return = self.projected_slot.is_some() || self.projected_pair.is_some();
        #[cfg(feature = "internal-checker")]
        let projected_return = projected_return || self.roots.independent_product.is_some();
        #[cfg(feature = "internal-checker")]
        let exact_mutated_return = {
            self.roots.exact_unary_contract_arithmetic=COLLECT && !projected_return
                && self.discarded_return.is_none()
                && !calls.structure.checker_integer_final_operations.is_empty()
                && super::checker_project::closed_projected_integer_narrow_body(calls);
            (self.roots.exact_returning_local_writes || self.roots.exact_unary_contract_arithmetic)
                && !projected_return && self.discarded_return.is_none() && COLLECT
        };
        #[cfg(not(feature = "internal-checker"))]
        let exact_mutated_return = false;
        #[cfg(feature = "internal-checker")]
        let exact_contract_enabled = self.roots.exact_unary_contract_arithmetic;
        #[cfg(not(feature = "internal-checker"))]
        let exact_contract_enabled = false;
        let control = drive_integer_block::<false, COLLECT, _, true>(
            calls, &mut self.roots, &mut self.block, self.tail, returns, &mut handle_call,
            &mut Some(&mut failures), &mut imports, (), suspend_integer,
            (projected_return || exact_mutated_return).then_some(&mut self.return_capture_work),
            (self.tail.is_some_and(is_integer_type)
                && ((suspend_integer && allow_ordinary_computed_returns && projected_return)
                    || (exact_mutated_return && (suspend_integer || exact_contract_enabled))))
                .then_some(&mut self.computed_returns),
            self.discarded_return.as_mut(),
        )?;
        let result = match (self.tail, control) {
            (_, IntegerControl::PendingCall(effect)) => return Some(ExactCallProgress::Pending(effect)),
            (_, IntegerControl::Fail(failure)) => return Some(ExactCallProgress::Failed(failure)),
            (None, IntegerControl::Continue(path)) if COLLECT && path.is_unreachable() => ActualCallResult::EmptyUnit,
            #[cfg(feature = "internal-checker")]
            (None, IntegerControl::Continue(path)) if self.contextual_entry.is_some() => {
                let (axis, entry) = self.contextual_entry.take()?;
                let [row] = path.0.as_slice() else { return None; };
                let exit = row.get(axis)?.singleton_value()?.clone();
                ActualCallResult::ContextualUnit { entry, exit }
            }
            #[cfg(feature = "internal-checker")]
            (None, IntegerControl::Returned) if self.contextual_entry.is_some() => return None,
            (None, IntegerControl::Continue(survivors)) if self.projected_pair.is_some() =>
                ActualCallResult::ProjectedUnitPair(ProjectedUnitPair { caller_axes: self.projected_pair?, survivors }),
            (None, IntegerControl::Continue(path)) if self.projected_slot.is_some() =>
                ActualCallResult::ProjectedUnit(path.project_entry(self.projected_slot?)?),
            (None, IntegerControl::Continue(_) | IntegerControl::Returned) => ActualCallResult::Unit,
            (Some(_), IntegerControl::Returned) if self.discarded_return == Some(true) =>
                ActualCallResult::Unit,
            (Some(_), IntegerControl::Continue(path)) if self.discarded_return.is_some() && path.is_unreachable() =>
                ActualCallResult::EmptyUnit,
            #[cfg(feature = "internal-checker")]
            (Some(_), IntegerControl::Returned) if self.roots.independent_product.is_some() => {
                ActualCallResult::Product(ProductReceipt::capture(&self.returned, &mut self.computed_returns, self.roots.independent_product.take()?, &mut self.return_capture_work)?)
            }
            (Some(_), IntegerControl::Returned) if self.projected_pair.is_some() => {
                let caller_axes = self.projected_pair?;
                let piece_count = self.returned.iter().try_fold(self.computed_returns.len(), |count, path| count.checked_add(path.state.0.len()))?;
                if piece_count == 0 { return None; }
                let mut pieces = Vec::with_capacity(piece_count);
                let mut computed = self.computed_returns.drain(..).peekable();
                for (index, path) in self.returned.iter().enumerate() {
                    while computed.peek().is_some_and(|(at, _)| *at == index) {
                        let ComputedIntegerReturn::Pair(piece) = computed.next()?.1 else { return None; };
                        pieces.push(piece);
                    }
                    let (alias, constant) = match path.value {
                        IntegerReturn::Const(value) => (None, Some(Rc::new(IntegerSet::singleton(value)))),
                        IntegerReturn::Alias(binding) => (Some(path.axes.iter().position(|axis| *axis == binding)?), None),
                    };
                    for row in &path.state.0 {
                        #[cfg(feature = "internal-checker")]
                        if self.roots.named_pair_rectangles {
                            row.require_named_pair_entry(self.roots.named_pair_bool_axis, &mut self.return_capture_work)?;
                        }
                        let output = if let Some(axis) = alias {
                            if row[axis].singleton_value().is_some() {
                                IntegerPairPartitionOutput::Singleton(Rc::clone(&row[axis]))
                            } else if let Some(slot) = (0..2).find(|slot| row.entry_alias(*slot, axis)) {
                                IntegerPairPartitionOutput::InputAlias(slot)
                            } else if serialize_affine {
                                let (slot, transform) = (0..2).find_map(|slot| {
                                    row.entry_affine(slot, axis).map(|transform| (slot, transform))
                                })?;
                                IntegerPairPartitionOutput::InputAffine(slot, transform)
                            } else {
                                return None;
                            }
                        } else {
                            IntegerPairPartitionOutput::Singleton(Rc::clone(constant.as_ref()?))
                        };
                        pieces.push(IntegerPairReturnPartition {
                            #[cfg(feature = "internal-checker")]
                            orders:row.formal_orders(2,&mut self.return_capture_work)?,
                            #[cfg(feature = "internal-checker")]
                            span: path.span,
                            anchor: row.projected_from,
                            inputs: [Rc::clone(&row[0]), Rc::clone(&row[1])],
                            output,
                        });
                    }
                }
                for (_, piece) in computed {
                    let ComputedIntegerReturn::Pair(piece) = piece else { return None; };
                    pieces.push(piece);
                }
                ActualCallResult::PartitionedIntegerPair(ProjectedIntegerPair { caller_axes, pieces })
            }
            (Some(_), IntegerControl::Returned) if self.projected_slot.is_some() => {
                let slot = self.projected_slot?;
                let piece_count = self.returned.iter().try_fold(self.computed_returns.len(), |count, path| count.checked_add(path.state.0.len()))?;
                if piece_count == 0 { return None; }
                let mut pieces = Vec::with_capacity(piece_count);
                let mut computed = self.computed_returns.drain(..).peekable();
                for (index, path) in self.returned.iter().enumerate() {
                    while computed.peek().is_some_and(|(at, _)| *at == index) {
                        let ComputedIntegerReturn::Projected(piece, history) = computed.next()?.1 else { return None; };
                        #[cfg(feature = "internal-checker")]
                        if self.roots.callable_history.is_some() { self.unary_receipt_history.push(history?); }
                        #[cfg(not(feature = "internal-checker"))]
                        let _ = history;
                        pieces.push(piece);
                    }
                    let alias = match path.value {
                        IntegerReturn::Const(_) => None,
                        IntegerReturn::Alias(binding) => Some(path.axes.iter().position(|axis| *axis == binding)?),
                    };
                    let constant = match path.value {
                        IntegerReturn::Const(value) => Some(Rc::new(IntegerSet::singleton(value))),
                        IntegerReturn::Alias(_) => None,
                    };
                    for row in &path.state.0 {
                        let input = Rc::clone(row.entry_domain(slot));
                        let output = if let Some(axis) = alias {
                            if row.entry_alias(slot, axis) && input.singleton_value().is_none() {
                                IntegerPartitionOutput::InputAlias
                            } else if row[axis].singleton_value().is_some() {
                                IntegerPartitionOutput::Singleton(Rc::clone(&row[axis]))
                            } else if serialize_affine {
                                IntegerPartitionOutput::InputAffine(row.entry_affine(slot, axis)?)
                            } else {
                                return None;
                            }
                        } else {
                            IntegerPartitionOutput::Singleton(Rc::clone(constant.as_ref()?))
                        };
                        #[cfg(feature = "internal-checker")]
                        if self.roots.callable_history.is_some() { self.unary_receipt_history.push(row.callable_history); }
                        pieces.push(IntegerReturnPartition { span: path.span, input, output });
                    }
                }
                for (_, piece) in computed {
                    let ComputedIntegerReturn::Projected(piece, history) = piece else { return None; };
                    #[cfg(feature = "internal-checker")]
                    if self.roots.callable_history.is_some() { self.unary_receipt_history.push(history?); }
                    #[cfg(not(feature = "internal-checker"))]
                    let _ = history;
                    pieces.push(piece);
                }
                ActualCallResult::PartitionedInteger(pieces)
            }
            #[cfg(feature = "internal-checker")]
            (Some(_), IntegerControl::Returned) if exact_mutated_return && !self.computed_returns.is_empty() => {
                let [(0, ComputedIntegerReturn::Exact(value))] = self.computed_returns.as_slice() else { return None; };
                if !self.returned.is_empty() { return None; }
                ActualCallResult::Integer(value.clone())
            }
            (Some(_), IntegerControl::Returned) => {
                let [path] = self.returned.as_slice() else { return None; };
                ActualCallResult::Integer(path.singleton_return()?.clone())
            }
            #[cfg(feature = "internal-checker")]
            (Some(_), IntegerControl::Continue(path)) if COLLECT && self.allow_empty_scalar_return && path.is_unreachable() =>
                ActualCallResult::EmptyScalar,
            (Some(_), IntegerControl::Continue(_)) => return None,
        };
        Some(ExactCallProgress::Done { active: self.roots.reached_obligation, result })
    }
}

#[cfg(feature = "internal-checker")]
type IntegerCalculationOperand<'a> = (Option<&'a BigInt>, Option<usize>);

#[cfg(feature = "internal-checker")]
fn ordinary_local_operand<'a>(
    calls: &FunctionCallSites, roots: &IntegerRoots<'_>, expected: &ScalarType,
    operand: &'a super::reference::CheckerOrdinaryIntegerOperand,
) -> Option<IntegerCalculationOperand<'a>> {
    use super::reference::CheckerOrdinaryIntegerOperand::{Lexical, Literal};
    match operand {
        Literal(value) => Some((Some(value), None)),
        Lexical(occurrence) => {
            let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(*occurrence)? else { return None; };
            let (axis, ty) = roots.lookup(binding)?;
            (ty == expected && calls.structure.checked_types.expressions.get(occurrence)? == expected)
                .then_some((None, Some(axis)))
        }
    }
}

#[cfg(feature = "internal-checker")]
fn checked_snapshot_operation<'a>(
    roots: &IntegerRoots<'_>, ty: &ScalarType, source: &ReferenceBindingId, operator: &BinaryOperator,
    literal: &'a BigInt, source_on_left: bool,
) -> Option<(AuthoredIntegerOperation, IntegerCalculationOperand<'a>, IntegerCalculationOperand<'a>)> {
    let (axis, actual) = roots.lookup(source)?;
    if actual != ty { return None; }
    let source = (None, Some(axis));
    let literal = (Some(literal), None);
    let (left, right) = if source_on_left { (source, literal) } else { (literal, source) };
    Some((AuthoredIntegerOperation::checked(operator)?, left, right))
}

#[cfg(feature = "internal-checker")]
fn singleton_calculation_operand<'a>(
    row: &'a IntegerRow, (literal, axis): IntegerCalculationOperand<'a>,
) -> Option<&'a BigInt> {
    literal.or_else(|| row.get(axis?)?.singleton_value())
}

#[cfg(feature = "internal-checker")]
enum ComputedProjectedValue {
    Singleton(Rc<IntegerSet>),
    Identity(usize),
    Affine(usize, Rc<IntegerAffineTransform>),
}

#[cfg(feature = "internal-checker")]
enum ComputedRowInteger {
    Singleton(BigInt),
    Affine(usize, IntegerAffineTransform),
}

// Identities of the checked integer operators preserve the complete
// lexical domain and its correlations. A signed -1 divisor still has the
// same lower-end overflow precondition as ordinary evaluation.
#[cfg(feature = "internal-checker")]
fn has_exact_extended_integer_identity(
    path: &IntegerInputs, operation: AuthoredIntegerOperation,
    left: IntegerCalculationOperand<'_>, right: IntegerCalculationOperand<'_>,
) -> bool {
    let identity_values = |left: Option<&BigInt>, right: Option<&BigInt>| match operation {
        AuthoredIntegerOperation::Multiply =>
            left.is_some_and(|value| value.bits() <= 1)
                || right.is_some_and(|value| value.bits() <= 1),
        AuthoredIntegerOperation::Divide | AuthoredIntegerOperation::Remainder =>
            right.is_some_and(|value| value.bits() == 1),
        _ => false,
    };
    if identity_values(left.0, right.0) { return true; }
    path.0.iter().all(|row| {
        let a = singleton_calculation_operand(row, left);
        let b = singleton_calculation_operand(row, right);
        (a.is_some() && b.is_some()) || identity_values(a, b)
            || (matches!(operation, AuthoredIntegerOperation::Divide | AuthoredIntegerOperation::Remainder)
                && left.1.zip(right.1).is_some_and(|(a, b)| row.canonical_axis(a) == row.canonical_axis(b)))
    })
}

#[cfg(feature = "internal-checker")]
fn compute_row_integer_operation(
    row: &IntegerRow, operation: AuthoredIntegerOperation,
    left: IntegerCalculationOperand<'_>, right: IntegerCalculationOperand<'_>,
    min: &BigInt, max: &BigInt,
) -> Option<ComputedRowInteger> {
    let fits = |value: &BigInt| value >= min && value <= max;
    let left_exact = singleton_calculation_operand(row, left);
    let right_exact = singleton_calculation_operand(row, right);
    if let (None, None, operation @ (AuthoredIntegerOperation::Divide | AuthoredIntegerOperation::Remainder)) =
        (left_exact, right_exact, operation)
    {
        if let Some((left, right)) = left.1.zip(right.1) {
            if row.canonical_axis(left) == row.canonical_axis(right) {
                // x/x and x%x are exact for a proven nonzero x. Equal
                // marginal sets alone are never a proof of equal operands.
                if row[left].contains(&BigInt::from(0)) { return None; }
                return Some(ComputedRowInteger::Singleton(BigInt::from(u8::from(
                    matches!(operation, AuthoredIntegerOperation::Divide),
                ))));
            }
        }
    }
    let (axis, reflected, offset) = match (left_exact, right_exact, operation) {
        (Some(left), Some(right), operation) if fits(left) && fits(right) => {
            let value = operation.apply(Cow::Borrowed(left), Cow::Borrowed(right), min, max)?;
            return fits(&value).then(|| ComputedRowInteger::Singleton(value));
        }
        (None, Some(value), AuthoredIntegerOperation::Add) if fits(value) => (left.1?, false, value.clone()),
        (Some(value), None, AuthoredIntegerOperation::Add) if fits(value) => (right.1?, false, value.clone()),
        (None, Some(value), AuthoredIntegerOperation::Subtract) if fits(value) => (left.1?, false, -value),
        (Some(value), None, AuthoredIntegerOperation::Subtract) if fits(value) => (right.1?, true, value.clone()),
        (None, Some(value), AuthoredIntegerOperation::Multiply)
        | (Some(value), None, AuthoredIntegerOperation::Multiply)
            if fits(value) && value.bits() <= 1 =>
        {
            if value.bits() == 0 { return Some(ComputedRowInteger::Singleton(BigInt::from(0))); }
            let axis = if left_exact.is_none() { left.1? } else { right.1? };
            (axis, value.sign() == num_bigint::Sign::Minus, BigInt::from(0))
        }
        (None, Some(value), AuthoredIntegerOperation::Divide | AuthoredIntegerOperation::Remainder)
            if fits(value) && value.bits() == 1 =>
        {
            let axis = left.1?;
            let reflected = value.sign() == num_bigint::Sign::Minus;
            if reflected && row[axis].contains(min) {
                return None;
            }
            if matches!(operation, AuthoredIntegerOperation::Remainder) {
                return Some(ComputedRowInteger::Singleton(BigInt::from(0)));
            }
            (axis, reflected, BigInt::from(0))
        }
        _ => return None,
    };
    let transform = IntegerAffineTransform { reflected, offset };
    transform.fits(&row[axis], min, max)?;
    Some(ComputedRowInteger::Affine(axis, transform))
}

#[cfg(feature = "internal-checker")]
fn realize_radix_rows(rows: Vec<IntegerRow>, work: &mut usize) -> Option<Vec<IntegerRow>> {
    let mut realized = Vec::with_capacity(rows.len());
    for row in rows {
        if let Some(exact) = realize_radix_witness(row, work)? {
            realized.push(exact);
        }
    }
    Some(realized)
}

// Select a feasible triple from the *already narrowed* rejecting row. The
// projection's input hull alone is not sufficient when residue classes have
// holes. Preserve all other typed axes and the original history identity.
#[cfg(feature = "internal-checker")]
fn realize_radix_witness(mut row:IntegerRow,work:&mut usize)->Option<Option<IntegerRow>> {
    if !independent_radix_factors(&row) {return None;}
    let Some(factors)=row.closed_radix.take() else {return Some(Some(row));};
    for relation in factors.iter() {
        let Some(realized)=realize_radix_factor(row,relation,work)? else {return Some(None);};
        row=realized;
    }
    Some(Some(row))
}

#[cfg(feature = "internal-checker")]
impl ClosedRadixAxes {
    fn endpoints(&self)->[Option<usize>;3] {[Some(self.input),self.quotient,self.remainder]}
}

#[cfg(feature = "internal-checker")]
fn independent_radix_factors(row:&IntegerRow)->bool {
    let Some(factors)=&row.closed_radix else {return true;};
    let mut seen=HashSet::new();
    for factor in factors.iter() {
        for axis in factor.endpoints().into_iter().flatten() {
            let canonical=row.canonical_axis(axis);
            if !seen.insert(canonical) || row.joint_orders().iter().any(|edge|
                edge.left==canonical || edge.right==canonical)
            {return false;}
        }
    }
    row.affine_classes().all(|class|
        seen.iter().filter(|&&axis|class.contains(axis)).take(2).count()<2)
}

#[cfg(feature = "internal-checker")]
fn realize_radix_factor(mut row:IntegerRow,relation:&ClosedRadixAxes,work:&mut usize)->Option<Option<IntegerRow>> {
    let read = |axis: Option<usize>| match axis {
        Some(axis) => row.get(axis).map(Rc::as_ref),
        None => Some(relation.domain.as_ref()),
    };
    let Some(projected) = super::symbolic_integer::signed_radix_projection(
        row.get(relation.input)?, read(relation.quotient)?, read(relation.remainder)?, &relation.radix, work,
    )? else { return Some(None); };
    for (axis, value) in [Some(relation.input), relation.quotient, relation.remainder].into_iter().zip(&projected.first) {
        if let Some(axis) = axis {
            let mut cost = row.equal_axes().len().saturating_add(1);
            row.charge_affine_replacement(axis, 1, &mut cost)?;
            charge_call_work(work, cost)?;
            row.replace_domain(axis, Rc::new(IntegerSet::singleton(value)));
        }
    }
    Some(Some(row))
}

#[cfg(feature = "internal-checker")]
fn radix_order_endpoints(row:&IntegerRow,ordered_axes:[usize;2])->Option<(usize,[usize;2])> {
    if row.entry.is_some() || !independent_radix_factors(row) {return None;}
    let axes=ordered_axes.map(|axis|row.canonical_axis(axis));
    row.closed_radix.as_ref()?.iter().enumerate().find_map(|(index,relation)| {
        let canonical=relation.endpoints().map(|axis|axis.map(|axis|row.canonical_axis(axis)));
        Some((index,[canonical.iter().position(|candidate|*candidate==Some(axes[0]))?,
            canonical.iter().position(|candidate|*candidate==Some(axes[1]))?]))
    })
}

#[cfg(feature = "internal-checker")]
fn realize_radix_order_witness(
    row: &IntegerRow, ordered_axes: [usize; 2], comparison: IntegerRelation, work: &mut usize,
) -> Option<Option<IntegerRow>> {
    let (index,endpoints) = radix_order_endpoints(row, ordered_axes)?;
    let relation = row.closed_radix.as_ref()?.get(index)?;
    let original_axes = [Some(relation.input), relation.quotient, relation.remainder];
    let read = |axis: Option<usize>| match axis {
        Some(axis) => row.get(axis).map(Rc::as_ref),
        None => Some(relation.domain.as_ref()),
    };
    let Some(point) = super::symbolic_integer::signed_radix_order_witness(
        read(Some(relation.input))?, read(relation.quotient)?, read(relation.remainder)?,
        &relation.radix, endpoints, comparison, work,
    )? else { return Some(None); };
    charge_call_work(work, row.len())?;
    let mut witness = row.clone();
    let values=Rc::make_mut(witness.closed_radix.as_mut()?);
    values.remove(index);
    if values.is_empty() {witness.closed_radix=None;}
    for (axis, value) in original_axes.into_iter().zip(point) {
        if let Some(axis) = axis {
            witness.charge_affine_replacement(axis, 1, work)?;
            witness.replace_domain(axis, Rc::new(IntegerSet::singleton(&value)));
        }
    }
    realize_radix_witness(witness,work)
}

#[cfg(feature = "internal-checker")]
impl IntegerInputs {
    fn bind_closed_radix(
        mut self, operation: AuthoredIntegerOperation, input: usize, radix: &BigInt, ty: &ScalarType, work: &mut usize,
    ) -> Option<Self> {
        let (min, max) = super::typecheck::integer_bounds(ty)?;
        let domain = Rc::new(IntegerSet::closed_interval(min.clone(), max.clone())?);
        charge_call_work(work, self.0.len().saturating_mul(5).saturating_add(1))?;
        for row in &mut self.0 {
            if row.entry.is_some() || row.affine.is_some() { return None; }
            if let Some(exact) = row.get(input)?.singleton_value() {
                let value = operation.apply(Cow::Borrowed(exact), Cow::Borrowed(radix), &min, &max)?;
                row.push(Rc::new(IntegerSet::singleton(&value)));
                continue;
            }
            let output = row.len();
            let input=row.canonical_axis(input);
            let factors=Rc::make_mut(row.closed_radix.get_or_insert_with(||Rc::new(Vec::new())));
            let index=if let Some(index)=factors.iter().position(|relation|relation.input==input) {
                index
            } else {
                factors.push(ClosedRadixAxes {input,quotient:None,remainder:None,radix:radix.clone(),
                    domain:Rc::clone(&domain),normalized:None});
                factors.len()-1
            };
            let relation=&mut factors[index];
            if &relation.radix!=radix || relation.domain!=domain {return None;}
            let binding=match operation {
                AuthoredIntegerOperation::Divide=>&mut relation.quotient,
                AuthoredIntegerOperation::Remainder=>&mut relation.remainder,
                _=>return None,
            };
            if let Some(alias)=*binding {
                row.append_alias(alias,Rc::clone(row.get(alias)?));
            } else {
                *binding=Some(output);
                relation.normalized=None;
                row.push(Rc::clone(&domain));
            }
            if !independent_radix_factors(row) {return None;}
        }
        Some(self)
    }

    fn close_radix_rows(self, materialize: bool, work: &mut usize) -> Option<Self> {
        const MAX_MATERIALIZED_RADIX_POINTS: usize = 64;
        let mut remaining = MAX_MATERIALIZED_RADIX_POINTS;
        let mut output = Vec::new();
        for row in self.0 {
            charge_call_work(work,1)?;
            if !independent_radix_factors(&row) {return None;}
            let count=row.closed_radix.as_ref().map_or(0,|factors|factors.len());
            let mut active=vec![row];
            // Removing a materialized factor must not change the indexes
            // of the earlier independent factors still waiting to close.
            for index in (0..count).rev() {
                let mut next=Vec::new();
                for row in active {
                    next.extend(Self::close_radix_factor(row,index,materialize,&mut remaining,work)?);
                }
                active=next;
            }
            output.extend(active);
        }
        Some(Self(output))
    }

    fn close_radix_factor(mut row:IntegerRow,index:usize,materialize:bool,remaining:&mut usize,
        work:&mut usize)->Option<Vec<IntegerRow>> {
        use super::symbolic_integer::signed_radix_projection;
        let relation=row.closed_radix.as_ref()?.get(index)?.clone();
        let mut output=Vec::new();
            if row.entry.is_some() { return None; }
            let endpoints = [Some(relation.input), relation.quotient, relation.remainder];
            for class in row.affine_classes() {
                // An affine local may depend on one radix coordinate, but
                // intersecting two coordinates would add a new equation to
                // the reduced product that this projection cannot represent.
                if endpoints.iter().flatten().filter(|&&axis| class.contains(row.canonical_axis(axis))).count() > 1 {
                    return None;
                }
            }
            let read = |axis: Option<usize>| match axis {
                Some(axis) => row.get(axis).map(|set| set.as_ref()),
                None => Some(relation.domain.as_ref()),
            };
            if !materialize && relation.normalized.as_ref().is_some_and(|saved|
                endpoints.into_iter().zip(saved).all(|(axis, previous)| match (axis, previous) {
                    (Some(axis), Some(previous)) => row.get(axis).is_some_and(|now| Rc::ptr_eq(now, previous)),
                    (None, None) => true,
                    _ => false,
                }))
            {
                return Some(vec![row]);
            }
            let Some(projected) = signed_radix_projection(row.get(relation.input)?, read(relation.quotient)?,
                read(relation.remainder)?, &relation.radix, work)? else { return Some(Vec::new()); };
            let input = IntegerSet::closed_interval(projected.first[0].clone(), projected.last[0].clone())?;
            let input = match row[relation.input].intersection(&input) {
                IntegerIntersection::Unchanged => Rc::clone(&row[relation.input]),
                IntegerIntersection::Changed(input) => Rc::new(input),
                IntegerIntersection::Empty => return None,
            };
            // All live endpoints denote different original bindings. Ordinary
            // aliases may constrain a single endpoint, but never equate two.
            for (i, axis) in endpoints.into_iter().enumerate() {
                if let Some(axis) = axis {
                    if endpoints[..i].iter().flatten().any(|other| row.canonical_axis(*other) == row.canonical_axis(axis)) {
                        return None;
                    }
                }
            }
            let alias_pass = row.equal_axes().len().saturating_add(1);
            let mut narrowed_cost = alias_pass.saturating_mul(3);
            for (axis, set) in endpoints.into_iter().zip([input.as_ref(), &projected.quotient, &projected.remainder]) {
                if let Some(axis) = axis {
                    row.charge_affine_replacement(axis, set.interval_count(), &mut narrowed_cost)?;
                }
            }
            charge_call_work(work, narrowed_cost)?;
            row.replace_domain(relation.input, input);
            if let Some(axis) = relation.quotient { row.replace_domain(axis, Rc::new(projected.quotient)); }
            if let Some(axis) = relation.remainder { row.replace_domain(axis, Rc::new(projected.remainder)); }
            if !materialize {
                charge_call_work(work, 4)?;
                let domains = endpoints.map(|axis| axis.and_then(|axis| row.get(axis).cloned()));
                Rc::make_mut(row.closed_radix.as_mut()?).get_mut(index)?.normalized = Some(domains);
                return Some(vec![row]);
            }
            let width = (&projected.last[0] - &projected.first[0]) + 1u8;
            let Ok(width) = usize::try_from(width) else { return Some(vec![row]); };
            if width > *remaining { return Some(vec![row]); }
            *remaining -= width;
            let mut copy_cost = row.len().saturating_add(alias_pass.saturating_mul(4)).saturating_add(5);
            for axis in endpoints.into_iter().flatten() {
                row.charge_affine_replacement(axis, 1, &mut copy_cost)?;
            }
            charge_call_work(work, width.saturating_mul(copy_cost))?;
            let mut point = projected.first[0].clone();
            for _ in 0..width {
                if row[relation.input].contains(&point) {
                    let quotient = &point / &relation.radix;
                    let remainder = &point % &relation.radix;
                    if relation.quotient.is_none_or(|axis| row[axis].contains(&quotient))
                        && relation.remainder.is_none_or(|axis| row[axis].contains(&remainder))
                    {
                        let mut exact = row.clone();
                        let factors=Rc::make_mut(exact.closed_radix.as_mut()?);
                        factors.remove(index);
                        if factors.is_empty() {exact.closed_radix=None;}
                        for (axis, value) in endpoints.into_iter().zip([&point, &quotient, &remainder]) {
                            if let Some(axis) = axis { exact.replace_domain(axis, Rc::new(IntegerSet::singleton(value))); }
                        }
                        output.push(exact);
                    }
                }
                point += 1u8;
            }
        Some(output)
    }

    fn overwrite_contextual_counter(
        self, operation: AuthoredIntegerOperation, axis: usize, amount: &BigInt, ty: &ScalarType,
        work: &mut usize,
    ) -> Option<Self> {
        use num_bigint::Sign::{Minus, NoSign, Plus};
        let (minimum, maximum) = super::typecheck::integer_bounds(ty)?;
        let width = &maximum - &minimum + BigInt::from(1u8);
        let (offset, wrapping) = match operation {
            AuthoredIntegerOperation::Add => (amount.clone(), None),
            AuthoredIntegerOperation::Subtract => (-amount, None),
            AuthoredIntegerOperation::WrappingAdd => match amount.sign() {
                Plus => (amount.clone(), Some((IntegerRelation::from_operator(&BinaryOperator::LessEqual)?, &maximum - amount, amount - &width))),
                Minus => (amount.clone(), Some((IntegerRelation::from_operator(&BinaryOperator::GreaterEqual)?, &minimum - amount, amount + &width))),
                NoSign => (amount.clone(), None),
            },
            _ => return None,
        };
        let mut rows = Vec::with_capacity(self.0.len());
        for row in self.0 {
            if row.entry.is_some() || row.has_closed_radix() { return None; }
            let domain = row.get(axis)?;
            charge_call_work(work, domain.interval_count().saturating_add(1))?;
            if let Some((relation, bound, wrapped)) = &wrapping {
                let (unwrapped, overflow) = domain.split_relation(*relation, bound);
                let offered = [(unwrapped, &offset), (overflow, wrapped)];
                let survivor_count = offered.iter().filter(|(domain, _)| !domain.is_empty()).count();
                let mut row = Some(row);
                let mut left = survivor_count;
                for (preimage, translation) in offered {
                    if preimage.is_empty() { continue; }
                    left = left.checked_sub(1)?;
                    let mut piece = if left == 0 { row.take()? } else {
                        let original = row.as_ref()?;
                        charge_call_work(work, original.len().saturating_add(original.equal_axes().len()))?;
                        original.clone()
                    };
                    if survivor_count > 1 {
                        piece.charge_affine_replacement(axis, preimage.interval_count(), work)?;
                        piece.replace_domain(axis, Rc::new(preimage));
                    }
                    let transform = IntegerAffineTransform::unit(false, translation.clone());
                    piece.write_contextual_affine_value(axis, transform, &minimum, &maximum, work)?;
                    rows.push(piece);
                }
            } else {
                let mut row = row;
                row.write_contextual_affine_value(axis, IntegerAffineTransform::unit(false, offset.clone()),
                    &minimum, &maximum, work)?;
                rows.push(row);
            }
        }
        Some(Self(rows))
    }

    fn finite_ordinary_calculation(
        self, operation: AuthoredIntegerOperation, left: IntegerCalculationOperand<'_>,
        right: IntegerCalculationOperand<'_>, ty: &ScalarType,
        work: &mut usize,
    ) -> Option<Self> {
        // Enumerate a small complete preimage, not a sample or a convex hull.
        const MAX_FINITE_ARITHMETIC_ATOMS: usize = 64;
        let (axis, literal, lexical_on_left) = match (left, right) {
            ((None, Some(axis)), (Some(literal), None)) => (axis, literal, true),
            ((Some(literal), None), (None, Some(axis))) => (axis, literal, false),
            _ => return None,
        };
        let (min, max) = super::typecheck::integer_bounds(ty)?;
        let one = BigInt::from(1u8);
        let mut remaining = MAX_FINITE_ARITHMETIC_ATOMS;
        let mut output = Vec::new();
        for row in self.0 {
            if row.affine.is_some() || row.entry.is_some() || row.has_closed_radix() { return None; }
            let domain = row.get(axis)?;
            charge_call_work(work, 1usize.saturating_add(domain.interval_count()))?;
            let copy_cost = row.len().saturating_mul(2)
                .saturating_add(row.equal_axes().len().saturating_mul(3)).saturating_add(10);
            for (first, last) in domain.intervals() {
                let count = usize::try_from(last - first + &one).ok()?;
                remaining = remaining.checked_sub(count)?;
                charge_call_work(work, copy_cost.saturating_mul(count))?;
                let mut input = first.clone();
                for index in 0..count {
                    let (left, right) = if lexical_on_left { (&input, literal) } else { (literal, &input) };
                    let value = operation.apply(Cow::Borrowed(left), Cow::Borrowed(right), &min, &max)?;
                    if value < min || value > max { return None; }
                    let mut piece = row.clone();
                    // Refining the old source preserves all of its aliases;
                    // the computed value belongs only to this exact preimage.
                    piece.replace_domain(axis, Rc::new(IntegerSet::singleton(&input)));
                    piece.push(Rc::new(IntegerSet::singleton(&value)));
                    output.push(piece);
                    if index + 1 < count { input += &one; }
                }
            }
        }
        Some(Self(output))
    }

    fn append_exact_integer_tree(
        &mut self, program: &ExactIntegerTree<'_>, allow_additive: bool, work: &mut usize,
    )->Option<()> {
        charge_call_work(work, program.steps.len().checked_mul(self.0.len().saturating_add(1))?)?;
        let mut stack=Vec::<BigInt>::new();
        for row in &mut self.0 {
            stack.clear();
            if let Some(value)=run_exact_integer_tree(program,row,&mut stack) {
                row.push(Rc::new(IntegerSet::singleton(&value)));
            } else if allow_additive {
                row.append_symbolic_integer_tree(program,work)?;
            } else {return None;}
        }
        Some(())
    }

    fn append_ordinary_calculation(
        &mut self, operation: AuthoredIntegerOperation,
        left: IntegerCalculationOperand<'_>, right: IntegerCalculationOperand<'_>, ty: &ScalarType,
        local_work: &mut Option<usize>, affine_work: &mut Option<usize>,
    ) -> Option<()> {
        let work = local_work.get_or_insert(0);
        // At most two operand inspections, one typed calculation, one output
        // cell and one pass through the input rows. Integer types end at 128 bits.
        charge_call_work(work, self.0.len().saturating_mul(5).saturating_add(1))?;
        let (min, max) = super::typecheck::integer_bounds(ty)?;
        for row in &mut self.0 {
            match compute_row_integer_operation(row, operation, left, right, &min, &max)? {
                ComputedRowInteger::Singleton(value) => row.push(Rc::new(IntegerSet::singleton(&value))),
                ComputedRowInteger::Affine(axis, transform)
                    if !transform.reflected && transform.offset.bits() == 0 =>
                {
                    // An identity of a non-anchor member is still an equality
                    // copy, not another member with a redundant transform.
                    let meter = affine_work.as_mut().filter(|_| row.affine.is_some()).unwrap_or(&mut *work);
                    charge_call_work(meter, row.equal_axes().len().saturating_add(1))?;
                    row.append_alias(axis, Rc::clone(&row[axis]));
                }
                ComputedRowInteger::Affine(axis, transform) => {
                    let transform = Rc::new(transform);
                    let meter = affine_work.as_mut().filter(|_| row.affine.is_some()).unwrap_or(&mut *work);
                    let plan = row.prepare_affine(axis, &row[axis], &transform, meter)?;
                    if matches!(&plan, AffineAppend::Member { .. }) {
                        affine_work.get_or_insert(0);
                    }
                    row.append_affine(plan);
                }
            }
        }
        // A declined row abandons the cursor; no partially evaluated lane or
        // collected diagnostics are published on an Unsupported result.
        Some(())
    }
}

#[cfg(feature = "internal-checker")]
enum ExactIntegerTreeStep<'a> {
    Literal(&'a BigInt),
    Axis(usize),
    Operation(&'a BinaryOperator, usize),
    Convert(usize),
}

#[cfg(feature = "internal-checker")]
#[derive(Default)]
struct ExactIntegerTree<'a> {
    steps: Vec<ExactIntegerTreeStep<'a>>,
    layouts: Vec<(&'a ScalarType, BigInt, BigInt, BigInt)>,
    casts: usize,
}

#[cfg(feature = "internal-checker")]
impl<'a> ExactIntegerTree<'a> {
    fn layout(&mut self, ty: &'a ScalarType) -> Option<usize> {
        if let Some(n) = self.layouts.iter().position(|(other, ..)| *other == ty) { return Some(n); }
        let (min, max) = super::typecheck::integer_bounds(ty)?;
        let modulus = &max - &min + 1u8;
        let n = self.layouts.len();
        self.layouts.push((ty, min, max, modulus));
        Some(n)
    }
}

#[cfg(feature = "internal-checker")]
pub(super) fn exact_numeric_conversion(
    calls: &FunctionCallSites, site: OccurrenceOrdinal,
) -> Option<(OccurrenceOrdinal, &ScalarType)> {
    use super::{CoreOperationId, ResolvedCallTarget};
    let signature = calls.checked_call_signatures.get(&site)?;
    let ResolvedCallTarget::Core(operation) = &calls.resolved_call_site(site)?.target else { return None; };
    if signature.overload.is_some() || signature.overload_origin.is_some() { return None; }
    let [source] = signature.parameters.as_slice() else { return None; };
    let [target] = signature.outputs.outputs.as_slice() else { return None; };
    let width = |ty| {
        let (min, max) = super::typecheck::integer_bounds(ty)?;
        Some((max - min).bits())
    };
    let ord = width(source)?.cmp(&width(&target.ty)?);
    if !matches!((operation, ord), (CoreOperationId::IntExtend, std::cmp::Ordering::Less)
        | (CoreOperationId::IntTrunc, std::cmp::Ordering::Greater)) { return None; }
    let OccurrenceNode::Expression(argument) = *calls.structure.edges.get(&(
        OccurrenceParent::Expression(site), OccurrenceEdge::CallArgument(0),
    ))? else { return None; };
    let types = &calls.structure.checked_types.expressions;
    (types.get(&site)? == &target.ty && types.get(&argument)? == source).then_some((argument, source))
}

#[cfg(feature = "internal-checker")]
pub(super) fn has_checked_additive_local_tree(calls:&FunctionCallSites)->bool {
    let structure=&calls.structure;
    if !structure.checker_has_exact_nested_integer_local {return false;}
    structure.projected_integer_locals.keys().any(|&(block,index)| {
        let Some(item)=structure.blocks.get(block.0).and_then(|frame|frame.items.iter().find(|item|item.position==index))
            else {return false;};
        let BlockItemKind::Binding(binding)=&item.kind else {return false;};
        let BindingInitialization::Outputs(outputs)=&binding.initialization else {return false;};
        let [receiver]=binding.receivers() else {return false;};
        if !outputs.secondary.is_empty() || receiver.contextual_storage.is_some() || !is_integer_type(&receiver.ty) {
            return false;
        }
        let mut pending=vec![outputs.primary];
        let mut operators=0usize;
        while let Some(site)=pending.pop() {
            if structure.checked_types.expressions.get(&site)!=Some(&receiver.ty) {return false;}
            if let Some((left,op,right))=structure.prepared_exact_integer_binary(site) {
                if !matches!(op,BinaryOperator::Add|BinaryOperator::Subtract)
                    && !(*op==BinaryOperator::Multiply && (structure.prepared_range_literals.contains_key(left)
                        || structure.prepared_range_literals.contains_key(right))) {return false;}
                operators+=1;
                pending.extend([*left,*right]);
            } else if !structure.prepared_range_literals.contains_key(&site)
                && !matches!(calls.prepared_plain_name(site),Some(PlainNameIdentity::Lexical(_)))
            {return false;}
        }
        operators>1
    })
}

#[cfg(feature = "internal-checker")]
fn exact_integer_tree<'a>(
    calls: &'a FunctionCallSites, roots: &IntegerRoots<'_>, source: OccurrenceOrdinal, ty: &'a ScalarType,
) -> Option<ExactIntegerTree<'a>> {
    exact_integer_tree_mode(calls, roots, source, ty, false)
}

#[cfg(feature = "internal-checker")]
fn exact_pure_integer_binary(
    structure: &OccurrenceStructure, site: OccurrenceOrdinal, wrapping: bool,
) -> Option<&(OccurrenceOrdinal, BinaryOperator, OccurrenceOrdinal)> {
    structure.prepared_exact_integer_binary(site).or_else(|| {
        if !wrapping { return None; }
        structure.prepared_machine_integer_binary.get(&site)
            .filter(|(_, operator, _)| *operator == BinaryOperator::WrappingAdd)
    })
}

#[cfg(feature = "internal-checker")]
fn exact_integer_tree_mode<'a>(
    calls: &'a FunctionCallSites, roots: &IntegerRoots<'_>, source: OccurrenceOrdinal, ty: &'a ScalarType,
    wrapping: bool,
) -> Option<ExactIntegerTree<'a>> {
    let structure = &calls.structure;
    let mut pending = vec![(source, ty, false)];
    let mut tape = ExactIntegerTree::default();
    while let Some((site, ty, post)) = pending.pop() {
        if structure.checked_types.expressions.get(&site) != Some(ty) {
            return None;
        }
        if let Some((left, op, right)) = exact_pure_integer_binary(structure, site, wrapping) {
            if post {
                let layout = tape.layout(ty)?;
                tape.steps.push(ExactIntegerTreeStep::Operation(op, layout));
            } else {
                pending.extend([(site, ty, true), (*right, ty, false), (*left, ty, false)]);
            }
        } else if let Some((argument, source_ty)) = exact_numeric_conversion(calls, site) {
            if post {
                let layout = tape.layout(ty)?;
                tape.steps.push(ExactIntegerTreeStep::Convert(layout));
                tape.casts = tape.casts.checked_add(1)?;
            } else {
                pending.extend([(site, ty, true), (argument, source_ty, false)]);
            }
        } else if let Some(literal) = structure.prepared_range_literals.get(&site) {
            if !super::typecheck::integer_literal_fits_type(literal, ty) { return None; }
            tape.steps.push(ExactIntegerTreeStep::Literal(literal));
        } else {
            let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(site)? else { return None; };
            let (axis, axis_ty) = roots.lookup(binding)?;
            if axis_ty != ty { return None; }
            tape.steps.push(ExactIntegerTreeStep::Axis(axis));
        }
    }
    Some(tape)
}

#[cfg(feature = "internal-checker")]
fn reinterpret_exact_integer(value: BigInt, min: &BigInt, max: &BigInt, modulus: &BigInt) -> BigInt {
    if &value >= min && &value <= max { return value; }
    // Reinterpret the retained bits with destination signedness. SEXT
    // versus ZEXT is already reflected by the typed source value.
    let residue = (value - min) % modulus;
    if residue.sign() == num_bigint::Sign::Minus {
        residue + modulus + min
    } else {
        residue + min
    }
}

#[cfg(feature = "internal-checker")]
pub(super) fn apply_exact_integer_conversion(
    calls: &FunctionCallSites, site: OccurrenceOrdinal, observed_type: &ScalarType, value: BigInt,
) -> Option<(ScalarType, BigInt)> {
    let (_, input) = exact_numeric_conversion(calls, site)?;
    if input != observed_type || !super::typecheck::integer_literal_fits_type(&value, input) { return None; }
    let target = calls.structure.checked_types.expressions.get(&site)?;
    let (min, max) = super::typecheck::integer_bounds(target)?;
    let modulus = &max - &min + 1u8;
    Some((target.clone(), reinterpret_exact_integer(value, &min, &max, &modulus)))
}

#[cfg(feature = "internal-checker")]
fn run_exact_integer_tree(
    tape: &ExactIntegerTree<'_>, row: &IntegerRow, stack: &mut Vec<BigInt>,
) -> Option<BigInt> {
    for step in &tape.steps {
        match *step {
            ExactIntegerTreeStep::Literal(value) => stack.push(value.clone()),
            ExactIntegerTreeStep::Axis(axis) => stack.push(row.get(axis)?.singleton_value()?.clone()),
            ExactIntegerTreeStep::Operation(operation, layout) => {
                let right = stack.pop()?;
                let left = stack.pop()?;
                let (_, min, max, _) = &tape.layouts[layout];
                stack.push(apply_observed_integer_operator_with_bounds(operation, left, right, min, max)?);
            }
            ExactIntegerTreeStep::Convert(layout) => {
                let value = stack.pop()?;
                let (_, min, max, modulus) = &tape.layouts[layout];
                stack.push(reinterpret_exact_integer(value, min, max, modulus));
            }
        }
    }
    if stack.len() != 1 { return None; }
    stack.pop()
}

#[cfg(feature = "internal-checker")]
fn exact_pure_return_plan<'a>(
    calls: &'a FunctionCallSites, expected: &'a ScalarType,
) -> Option<(ExactIntegerTree<'a>, super::ByteSpan)> {
    let structure = &calls.structure;
    if integer_tail_type(calls)? != expected || !calls.checker_pure_calling_frame()
        || !calls.callable_escapes.is_empty() || !structure.module_storage_uses.is_empty()
        || !structure.checker_direct_targets.is_empty()
    { return None; }
    let [block] = structure.blocks.as_slice() else { return None; };
    let [item] = block.items.as_slice() else { return None; };
    let BlockItemKind::FinalOutput(slot) = item.kind else { return None; };
    if block.unsafe_context || structure.root.0 != 0 || slot.output != 0 { return None; }
    if exact_pure_integer_binary(structure, slot.expression, true).is_none()
        && exact_numeric_conversion(calls, slot.expression).is_none() { return None; }
    let formals = calls.boundary.checker_parameter_bindings.as_deref()?;
    let parameters = &calls.boundary.parameters;
    if formals.len() != parameters.len() { return None; }
    let mut roots = IntegerRoots::default();
    for (formal, parameter) in formals.iter().zip(parameters) {
        if !is_integer_type(&parameter.ty) { return None; }
        roots.add(formal, &parameter.ty);
    }
    // The complete input tuple is exact; a modular result needs no affine
    // approximation. Keep the ordinary symbolic expression lane unchanged.
    let tape = exact_integer_tree_mode(calls, &roots, slot.expression, expected, true)?;
    // A built-in numeric value operation is not a user callable or an ABI
    // boundary. No other evaluated call may disappear into this shortcut.
    if tape.casts != calls.call_occurrences.len() { return None; }
    Some((tape, slot.span))
}

#[cfg(feature = "internal-checker")]
pub(super) fn has_exact_pure_return_conversions(calls: &FunctionCallSites) -> bool {
    !calls.call_occurrences.is_empty()
        && integer_tail_type(calls).is_some_and(|ty| exact_pure_return_plan(calls, ty).is_some())
}

#[cfg(feature = "internal-checker")]
pub(super) fn exact_pure_integer_tree_return(
    calls: &FunctionCallSites, expected: &ScalarType, arguments: &[&BigInt],
) -> Option<(BigInt, super::ByteSpan)> {
    let Some((tape, output)) = exact_pure_return_plan(calls, expected) else {
        // Ordered immutable locals use the same exact typed operation tape,
        // with each binding installed before its dependents are evaluated.
        return ordinary_scalar_arithmetic::exact_return_at_entry(calls, expected, arguments);
    };
    let parameters = &calls.boundary.parameters;
    if arguments.len() != parameters.len() || !parameters.iter().zip(arguments)
        .all(|(parameter, argument)| super::typecheck::integer_literal_fits_type(argument, &parameter.ty))
    { return None; }
    Some((run_exact_integer_tree(&tape, &exact_integer_entry_row(arguments), &mut Vec::new())?, output))
}

#[cfg(feature = "internal-checker")]
fn computed_projected_value(
    row: &IntegerRow, formal: Option<usize>, width: usize, operation: AuthoredIntegerOperation,
    left: IntegerCalculationOperand<'_>, right: IntegerCalculationOperand<'_>,
    min: &BigInt, max: &BigInt,
) -> Option<ComputedProjectedValue> {
    let (axis, mut transform) = match compute_row_integer_operation(row, operation, left, right, min, max)? {
        ComputedRowInteger::Singleton(value) =>
            return Some(ComputedProjectedValue::Singleton(Rc::new(IntegerSet::singleton(&value)))),
        ComputedRowInteger::Affine(axis, transform) => (axis, transform),
    };
    let entry_relation = |slot| {
        if row.entry_alias(slot, axis) {
            Some((slot, None))
        } else {
            Some((slot, Some(row.entry_affine(slot, axis)?)))
        }
    };
    let (origin, inner) = match formal {
        Some(formal) => entry_relation(formal)?,
        None => (0..width).find(|slot| row.entry_alias(*slot, axis)).map(|slot| (slot, None))
            .or_else(|| (0..width).find_map(entry_relation))?,
    };
    if let Some(inner) = inner {
        transform = transform.compose(&inner);
    }
    if !transform.reflected && transform.offset.bits() == 0 {
        Some(ComputedProjectedValue::Identity(origin))
    } else {
        Some(ComputedProjectedValue::Affine(origin, Rc::new(transform)))
    }
}

fn exact_integer_entry_row(exact: &[&BigInt]) -> IntegerRow {
    exact.iter().map(|value| Rc::new(IntegerSet::singleton(value))).collect()
}

#[cfg(feature = "internal-checker")]
#[derive(Clone)]
enum ParallelScalarSource {
    Copy(usize),
    Literal(Rc<IntegerSet>),
    Affine(usize, Rc<IntegerAffineTransform>),
}

#[cfg(feature = "internal-checker")]
pub(super) fn parallel_scalar_call_operand(calls: &FunctionCallSites, rhs: OccurrenceOrdinal, ty: &ScalarType) -> bool {
    is_integer_type(ty) && calls.structure.checker_direct_targets.contains_key(&rhs)
        && calls.checked_call_signatures.get(&rhs).is_some_and(|signature|
            matches!(signature.parameters.as_slice(), [argument] if is_integer_type(argument))
                && matches!(signature.outputs.outputs.as_slice(), [output] if &output.ty == ty))
}

#[cfg(feature = "internal-checker")]
fn parallel_assignment_call(
    calls: &FunctionCallSites, roots: &mut IntegerRoots<'_>, position: BlockPosition,
) -> Option<ParallelAssignmentCall> {
    let group = calls.assignments.get(&(position.block, position.item))?;
    if !group.rhs_evaluations().any(|right| calls.structure.checker_direct_targets.contains_key(&right.expression)) {
        return None;
    }
    let authored = exact_lexical_scalar_assignment_members(calls, position)?;
    if authored.len() < 2 || roots.projected_entry_axis.is_some() { return None; }
    let width = roots.axes.len();
    charge_call_work(roots.ordinary_local_work.get_or_insert(0),
        width.saturating_mul(2).saturating_add(authored.len().saturating_mul(8)))?;
    let mut changes = vec![None; width];
    let mut used = vec![false; width];
    let mut retained = Vec::new();
    for (binding, ty, rhs, _) in authored {
        let (axis, actual) = roots.lookup(binding)?;
        if axis < roots.parameters || ty != actual || std::mem::replace(used.get_mut(axis)?, true) {
            return None;
        }
        if parallel_scalar_call_operand(calls, rhs, ty) {
            retained.push((rhs, axis));
        } else {
            // Only authored lexical reads / literals are independent of
            // the pending call. Other operand effects need their own step.
            changes[axis] = Some(lexical_parallel_operand(calls, roots, ty, rhs)?);
        }
    }
    (!retained.is_empty()).then_some(ParallelAssignmentCall {
        changes, calls: retained, next: 0, temporary: 0,
    })
}

#[cfg(feature = "internal-checker")]
fn ordinary_parallel_assignment<'a>(
    calls: &'a FunctionCallSites, roots: &mut IntegerRoots<'a>, position: BlockPosition, state: IntegerInputs,
    failures: &mut Option<&mut IntegerFailureCollection<'a, '_>>,
) -> Option<IntegerInputs> {
    enum Value {
        Expression(OccurrenceOrdinal),
        Arm(BlockOrdinal),
    }
    let authored = exact_lexical_scalar_assignment_members(calls, position)?;
    if authored.len() < 2 || roots.projected_entry_axis.is_some() { return None; }

    let width = roots.axes.len();
    let mut destinations = vec![false; width];
    let mut members = Vec::with_capacity(authored.len());
    charge_call_work(roots.ordinary_local_work.get_or_insert(0),
        width.saturating_add(authored.len().saturating_mul(8)))?;
    for (binding, expected, rhs, _) in authored {
        let (axis, ty) = roots.lookup(binding)?;
        if axis < roots.parameters || ty != expected || std::mem::replace(destinations.get_mut(axis)?, true) {
            return None;
        }
        members.push((axis, ty, rhs));
    }

    // Keep each lane in its old storage coordinates until the complete group
    // is evaluated. A later RHS can therefore still read any old destination
    // and correlated choices refine the same old row, not a new value.
    let mut lanes = vec![(state, Vec::<ParallelScalarSource>::new())];
    for &(_, ty, rhs) in &members {
        if lanes.is_empty() { break; }
        if !matches!(calls.conditionals.get(&rhs), Some(ConditionalRegion::Value { .. })) {
            if let Some(value) = lexical_parallel_operand(calls, roots, ty, rhs) {
                for (_, sources) in &mut lanes {
                    charge_call_work(roots.ordinary_local_work.get_or_insert(0), 1)?;
                    sources.push(value.clone());
                }
                continue;
            }
        }
        let mut selected = Vec::new();
        for (path, sources) in lanes {
            // Traverse each reached nested value arm in source order. Push
            // children in reverse so the selected then-arm is visited first.
            // Sources are old binding identities, not values captured before
            // a nested decision can refine them.
            let mut pending = vec![(path, Value::Expression(rhs), None::<(OccurrenceOrdinal, bool)>)];
            while let Some((mut lane, value, decision)) = pending.pop() {
                if let Some((condition, accepted)) = decision {
                    if let Some(history) = roots.callable_history {
                        let at = calls.occurrences.get(condition.0)?.span;
                        history.borrow_mut().append_rows(&mut lane, at, accepted)?;
                    }
                }
                let expression = match value {
                    Value::Expression(expression) => expression,
                    Value::Arm(arm) => {
                        if let Some(leaf) = checked_conditional_scalar_leaf(&calls.structure, arm) {
                            leaf
                        } else {
                            // A directive can refine an old coordinate but
                            // does not replace it. The ordinary cursor must
                            // see the actual authored prefix before any RHS
                            // result is selected.
                            charge_call_work(roots.ordinary_local_work.get_or_insert(0), sources.len().saturating_add(1))?;
                            for (state, captured) in freeze_parallel_rhs_before_arm(calls, roots, arm, lane, sources.clone())? {
                                for (output, operand) in ordinary_parallel_scalar_arm(calls, roots, arm, ty, state, &captured, failures)? {
                                    charge_call_work(roots.ordinary_local_work.get_or_insert(0), captured.len().saturating_add(1))?;
                                    let mut extended = captured.clone();
                                    extended.push(operand);
                                    selected.push((output, extended));
                                }
                            }
                            continue;
                        }
                    }
                };
                if let Some(ConditionalRegion::Value { condition, then_block, else_block, resume, .. }) =
                    calls.conditionals.get(&expression)
                {
                    let structure = &calls.structure;
                    if *resume != expression || structure.checked_types.expressions.get(&expression) != Some(ty)
                        || structure.checked_types.expressions.get(condition) != Some(&ScalarType::Bool)
                        || structure.checker_contextual_occurrences.contains(condition)
                    {
                        return None;
                    }
                    let ordinary = if let Some(compound) = lane.callable_compound_branch(calls, *condition, roots, [true, true])? {
                        Some(compound)
                    } else {
                        lane.ordinary_predicate_at(&calls.structure, *condition, roots, [true, true])?
                    };
                    let branches = if let Some([no, yes]) = ordinary {
                        [(yes, *then_block), (no, *else_block)]
                    } else {
                        ordinary_scalar_conditional_lanes(calls, roots, lane, expression, false)?
                    };
                    for (branch, (child, arm)) in branches.into_iter().enumerate().rev() {
                        if child.is_unreachable() { continue; }
                        charge_call_work(roots.ordinary_local_work.get_or_insert(0), 1)?;
                        pending.push((child, Value::Arm(arm), Some((*condition, branch == 0))));
                    }
                    continue;
                }
                for (output, operand) in ordinary_parallel_leaf(calls, roots, ty, expression, lane)? {
                    charge_call_work(roots.ordinary_local_work.get_or_insert(0), sources.len().saturating_add(1))?;
                    let mut extended = sources.clone();
                    extended.push(operand);
                    selected.push((output, extended));
                }
            }
        }
        lanes = selected;
    }

    let mut joined = IntegerInputs::default();
    if lanes.iter().any(|(_, sources)| sources.iter().any(|source| matches!(source, ParallelScalarSource::Affine(..)))) {
        roots.affine_work.get_or_insert(0);
    }
    let work = roots.ordinary_local_work.get_or_insert(0);
    for (path, sources) in lanes {
        charge_call_work(work, width.saturating_add(sources.len()))?;
        let mut changes = vec![None; width];
        for ((axis, _, _), source) in members.iter().zip(sources) { changes[*axis] = Some(source); }
        let mut updated = path.parallel_overwrite(&changes, work)?;
        charge_call_work(work, updated.0.len())?;
        joined.0.append(&mut updated.0);
    }
    Some(joined)
}

#[cfg(feature = "internal-checker")]
fn ordinary_parallel_leaf(
    calls: &FunctionCallSites, roots: &mut IntegerRoots<'_>, ty: &ScalarType,
    expression: OccurrenceOrdinal, lane: IntegerInputs,
) -> Option<Vec<(IntegerInputs, ParallelScalarSource)>> {
    if let Some(source) = lexical_parallel_operand(calls, roots, ty, expression) {
        return Some(vec![(lane, source)]);
    }
    let structure = &calls.structure;
    if structure.checked_types.expressions.get(&expression) != Some(ty)
        || structure.checker_contextual_occurrences.contains(&expression)
    {
        return None;
    }
    if is_integer_type(ty) {
        let (operator, [left, right]) = structure.checker_integer_assignment_operations.get(&expression)
            .or_else(|| structure.checker_integer_final_operations.get(&expression))?;
        let operand = |at: &OccurrenceOrdinal| {
            if structure.checked_types.expressions.get(at) != Some(ty)
                || structure.checker_contextual_occurrences.contains(at)
            {
                return None;
            }
            if let Some(literal) = structure.checker_integer_literals.get(at) {
                return Some((Some(literal), None));
            }
            let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(*at)? else { return None; };
            let (axis, actual) = roots.lookup(binding)?;
            (actual == ty).then_some((None, Some(axis)))
        };
        let left = operand(left)?;
        let right = operand(right)?;
        let operation = AuthoredIntegerOperation::checked(operator)?;
        let (min, max) = super::typecheck::integer_bounds(ty)?;
        let work = roots.ordinary_local_work.get_or_insert(0);
        let mut output = Vec::new();
        charge_call_work(work, lane.0.len().saturating_mul(5).saturating_add(1))?;
        for row in lane.0 {
            let source = match compute_row_integer_operation(&row, operation, left, right, &min, &max)? {
                ComputedRowInteger::Singleton(value) =>
                    ParallelScalarSource::Literal(Rc::new(IntegerSet::singleton(&value))),
                ComputedRowInteger::Affine(axis, transform) if transform.identity_everywhere() =>
                    ParallelScalarSource::Copy(axis),
                ComputedRowInteger::Affine(axis, transform) =>
                    ParallelScalarSource::Affine(axis, Rc::new(transform)),
            };
            output.push((IntegerInputs(vec![row]), source));
        }
        return Some(output);
    }
    if *ty != ScalarType::Bool { return None; }
    // Capture the Boolean produced by this RHS without changing any
    // destinations. Preserve real short-circuit decisions, but do not
    // introduce a branch event solely to encode a Boolean value.
    let [no, yes] = if let Some(partitions) = lane.callable_compound_branch(calls, expression, roots, [true, true])? {
        partitions
    } else if let Some(partitions) = lane.ordinary_predicate_at(structure, expression, roots, [true, true])? {
        partitions
    } else {
        let predicate = structure.checker_simple_bool_values.get(&expression)?;
        let (yes, no, _) = lane.split(roots, predicate)?;
        [no, yes]
    };
    Some([(no, 0u8), (yes, 1u8)].into_iter().filter_map(|(path, value)| {
        (!path.is_unreachable()).then(|| (path,
            ParallelScalarSource::Literal(Rc::new(IntegerSet::singleton(&BigInt::from(value))))))
    }).collect())
}

/// A typed lexical scalar write which is physically in a value arm.
#[cfg(feature = "internal-checker")]
pub(super) fn scalar_value_arm_assignment(calls: &FunctionCallSites, position: BlockPosition)
    -> Option<(&ReferenceBindingId, &ScalarType, OccurrenceOrdinal)>
{
    if !calls.conditionals.values().any(|conditional| matches!(conditional,
        ConditionalRegion::Value { then_block, else_block, .. }
            if *then_block == position.block || *else_block == position.block))
    {
        return None;
    }
    let (binding, ty, rhs, destination) = checked_scalar_assignment(calls, position)?;
    let structure = &calls.structure;
    if !is_integer_type(ty) || structure.checked_types.expressions.get(&rhs) != Some(ty)
        || structure.checker_contextual_occurrences.contains(&destination)
        || structure.checker_contextual_occurrences.contains(&rhs)
        || !(structure.checker_integer_literals.contains_key(&rhs)
            || matches!(calls.prepared_plain_name(rhs), Some(PlainNameIdentity::Lexical(_))))
    {
        return None;
    }
    Some((binding, ty, rhs))
}

#[cfg(feature = "internal-checker")]
fn private_value_arm_binding(calls: &FunctionCallSites, position: BlockPosition, binding: &ReferenceBindingId) -> bool {
    let structure = &calls.structure;
    structure.blocks.get(position.block.0).is_some_and(|block| block.items.iter()
        .take_while(|item| item.position < position.item)
        .any(|item| matches!(item.kind, BlockItemKind::Binding(_))
            && (structure.checker_integer_locals.get(&(position.block, item.position)) == Some(binding)
                || structure.checker_ordinary_scalar_locals.get(&(position.block, item.position))
                    .is_some_and(|local| &local.binding == binding))))
}

/// Preserve already evaluated operands across a reached later arm which
/// changes their lexical origin. Only an exact literal or a surviving
/// pre-state representative can carry a captured value forward.
#[cfg(feature = "internal-checker")]
fn freeze_parallel_rhs_before_arm(
    calls: &FunctionCallSites, roots: &mut IntegerRoots<'_>, arm: BlockOrdinal,
    lane: IntegerInputs, captured: Vec<ParallelScalarSource>,
) -> Option<Vec<(IntegerInputs, Vec<ParallelScalarSource>)>> {
    if captured.is_empty() { return Some(vec![(lane, captured)]); }
    let width = roots.axes.len();
    let items = &calls.structure.blocks.get(arm.0)?.items;
    charge_call_work(roots.ordinary_local_work.get_or_insert(0), items.len().saturating_add(1))?;
    let mut written = HashSet::new();
    for item in items {
        if let BlockItemKind::Assignment { group } = item.kind {
            let (binding, _, _) = scalar_value_arm_assignment(calls, group)?;
            if let Some((axis, _)) = roots.lookup(binding) { written.insert(axis); }
        }
    }
    {
        let affected = |source: &ParallelScalarSource| match source {
            ParallelScalarSource::Copy(axis) | ParallelScalarSource::Affine(axis, _) => written.contains(axis),
            ParallelScalarSource::Literal(_) => false,
        };
        if !captured.iter().any(affected) { return Some(vec![(lane, captured)]); }
        let work = roots.ordinary_local_work.get_or_insert(0);
        let mut output = Vec::new();
        for row in lane.0 {
            if row.len() != width || row.entry.is_some() { return None; }
            let mut saved = Vec::with_capacity(captured.len());
            charge_call_work(work, captured.len().saturating_add(1))?;
            for source in &captured {
                let (axis, outer_transform) = match source {
                    ParallelScalarSource::Copy(axis) if written.contains(axis) => (*axis, None),
                    ParallelScalarSource::Affine(axis, transform) if written.contains(axis) => (*axis, Some(transform)),
                    _ => { saved.push(source.clone()); continue; }
                };
                if let Some(exact) = row.get(axis)?.singleton_value() {
                    let value = outer_transform.map_or_else(|| exact.clone(), |map| map.apply_point(exact));
                    saved.push(ParallelScalarSource::Literal(Rc::new(IntegerSet::singleton(&value))));
                    continue;
                }
                let origin = row.canonical_axis(axis);
                let affine = row.affine_class(origin);
                let equality_cost = (usize::BITS - row.equal_axes().len().leading_zeros()) as usize;
                let affine_cost = affine.map_or(0, |class|
                    (usize::BITS - class.members.len().leading_zeros()) as usize);
                charge_call_work(work, width.saturating_mul(
                    equality_cost.saturating_add(affine_cost.saturating_mul(2)).saturating_add(4)))?;
                let (other, relation) = (0..width).filter(|other| !written.contains(other)).find_map(|other| {
                    let candidate = row.canonical_axis(other);
                    if candidate == origin {
                        Some((other, None))
                    } else {
                        Some((other, Some(affine?.between(candidate, origin)?)))
                    }
                })?;
                let value = match (outer_transform, relation) {
                    (None, None) => ParallelScalarSource::Copy(other),
                    (None, Some(map)) => ParallelScalarSource::Affine(other, map),
                    (Some(map), None) => ParallelScalarSource::Affine(other, Rc::clone(map)),
                    (Some(outer), Some(inner)) => {
                        let map = outer.compose(&inner);
                        if map.identity_everywhere() { ParallelScalarSource::Copy(other) }
                        else { ParallelScalarSource::Affine(other, Rc::new(map)) }
                    }
                };
                saved.push(value);
            }
            output.push((IntegerInputs(vec![row]), saved));
        }
        Some(output)
    }
}

#[cfg(feature = "internal-checker")]
fn ordinary_parallel_scalar_arm<'a>(
    calls: &'a FunctionCallSites, roots: &mut IntegerRoots<'a>, arm: BlockOrdinal, ty: &'a ScalarType,
    lane: IntegerInputs, earlier: &[ParallelScalarSource], failures: &mut Option<&mut IntegerFailureCollection<'a, '_>>,
) -> Option<Vec<(IntegerInputs, ParallelScalarSource)>> {
    let structure = &calls.structure;
    let region = structure.blocks.get(arm.0)?;
    let (tail, prefix) = region.items.split_last()?;
    let BlockItemKind::FinalOutput(slot) = tail.kind else { return None; };
    if region.unsafe_context || prefix.is_empty() || slot.output != 0 || region.final_outputs().nth(1).is_some()
        || structure.edges.get(&(OccurrenceParent::Block(arm), OccurrenceEdge::FinalOutput {
            item: slot.item, output: 0,
        })) != Some(&OccurrenceNode::Expression(slot.expression))
        || !prefix.iter().all(|item| match &item.kind {
            BlockItemKind::Evaluation { expression } => structure.checker_directives.contains_key(expression),
            BlockItemKind::Assignment { group } => scalar_value_arm_assignment(calls, *group)
                .is_some_and(|(binding, ty, _)| {
                    if private_value_arm_binding(calls, *group, binding) { return true; }
                    // A prior operand with a deferred lexical origin denotes
                    // its already captured value. Do not move that origin
                    // until a separate internal temporary can represent it.
                    roots.lookup(binding).is_some_and(|(axis, actual)| axis >= roots.parameters
                        && actual == ty && !earlier.iter().any(|saved| match saved {
                            ParallelScalarSource::Copy(origin) | ParallelScalarSource::Affine(origin, _) =>
                                *origin == axis,
                            ParallelScalarSource::Literal(_) => false,
                        }))
                }),
            BlockItemKind::Binding(binding) => match (binding.receivers(), &binding.initialization) {
                ([receiver], BindingInitialization::Outputs(outputs))
                    if receiver.contextual_storage.is_none() && outputs.secondary.is_empty()
                        && (is_integer_type(&receiver.ty) || receiver.ty == ScalarType::Bool)
                        && structure.checked_types.expressions.get(&outputs.primary) == Some(&receiver.ty)
                        && !structure.checker_contextual_occurrences.contains(&outputs.primary) =>
                    scalar_call_literal(structure, outputs.primary, &receiver.ty, true).is_some()
                        || matches!(calls.prepared_plain_name(outputs.primary), Some(PlainNameIdentity::Lexical(_)))
                        || structure.checker_ordinary_scalar_locals.get(&(arm, item.position)).is_some_and(|local|
                            matches!(local.kind, super::reference::CheckerOrdinaryScalarLocalKind::Arithmetic { .. })),
                _ => false,
            },
            _ => false,
        })
    {
        return None;
    }
    charge_call_work(roots.ordinary_local_work.get_or_insert(0), prefix.len())?;
    let mut output = Vec::new();
    let depth = roots.axes.len();
    let mut cursor = IntegerBlockCursor::new(arm, depth, lane);
    let mut capture_work = 0;
    let mut imports: &mut [Option<ImportedLocal<'a>>] = &mut [];
    let previous_arm = roots.parallel_value_arm.replace(arm);
    let result = drive_integer_block::<false, true, _, false>(calls, roots, &mut cursor,
        Some(ty), Some(&mut output), &mut None, failures, &mut imports, (), false, Some(&mut capture_work), None, None);
    roots.parallel_value_arm = previous_arm;
    let result = result?;
    charge_call_work(roots.ordinary_local_work.get_or_insert(0), capture_work)?;
    match result {
        IntegerControl::Returned => {},
        IntegerControl::Continue(empty) if empty.is_unreachable() && output.is_empty() => return Some(Vec::new()),
        _ => return None,
    }
    if roots.axes.len() != depth { return None; }
    let mut projected = Vec::new();
    for IntegerReturningPath { ty: actual, state, axes, value, .. } in output {
        if actual != ty || axes.len() < depth { return None; }
        let source = match value {
            IntegerReturn::Alias(binding) => Some(axes.iter().position(|&axis| axis == binding)?),
            IntegerReturn::Const(_) => None,
        };
        for mut row in state.0 {
            charge_call_work(roots.ordinary_local_work.get_or_insert(0), axes.len().saturating_add(1))?;
            let operand = if let Some(source) = source {
                let origin = row.canonical_axis(source);
                if origin < depth {
                    ParallelScalarSource::Copy(origin)
                } else if let Some(value) = row.get(origin)?.singleton_value() {
                    ParallelScalarSource::Literal(Rc::new(IntegerSet::singleton(value)))
                } else {
                    // The original affine preimage must survive projection.
                    // A range alone cannot prove what the sibling RHS reads.
                    let class = row.affine_class(origin)?;
                    if class.anchor >= depth { return None; }
                    let work = roots.ordinary_local_work.get_or_insert(0);
                    let lookup = (usize::BITS - class.members.len().leading_zeros()) as usize;
                    charge_call_work(work, lookup.saturating_add(4))?;
                    ParallelScalarSource::Affine(class.anchor, class.between(class.anchor, origin)?)
                }
            } else {
                let IntegerReturn::Const(value) = value else { return None; };
                ParallelScalarSource::Literal(Rc::new(IntegerSet::singleton(value)))
            };
            row.truncate(depth);
            projected.push((IntegerInputs(vec![row]), operand));
        }
    }
    Some(projected)
}

#[cfg(feature = "internal-checker")]
fn lexical_parallel_operand(
    calls: &FunctionCallSites, roots: &IntegerRoots<'_>, ty: &ScalarType, expr: OccurrenceOrdinal,
) -> Option<ParallelScalarSource> {
    let structure = &calls.structure;
    if structure.checked_types.expressions.get(&expr)? != ty || structure.checker_contextual_occurrences.contains(&expr) {
        return None;
    }
    if let Some(value) = scalar_call_literal(structure, expr, ty, true) {
        return Some(ParallelScalarSource::Literal(Rc::new(IntegerSet::singleton(value))));
    }
    let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(expr)? else { return None; };
    let (axis, source_ty) = roots.lookup(binding)?;
    (source_ty == ty).then_some(ParallelScalarSource::Copy(axis))
}

#[cfg(feature = "internal-checker")]
impl IntegerInputs {
    fn parallel_overwrite(self, changes: &[Option<ParallelScalarSource>], work: &mut usize) -> Option<Self> {
        self.parallel_overwrite_with_temporary(changes, 0, work)
    }

    fn parallel_overwrite_with_temporary(mut self, changes: &[Option<ParallelScalarSource>], extra: usize, work: &mut usize) -> Option<Self> {
        let authored = changes.len();
        let affine_count = changes.iter().filter(|change| matches!(change,
            Some(ParallelScalarSource::Affine(..)))).count();
        for row in &mut self.0 {
            if row.entry.is_some() || row.len() != authored.checked_add(extra)? { return None; }
            let levels = (usize::BITS - row.equal_axes().len().leading_zeros()) as usize;
            let width = row.len();
            charge_call_work(work, 1usize.saturating_add(width.saturating_mul(5usize.saturating_add(levels))))?;
            // Build all new cells and equality classes from the complete
            // pre-write row. No destination changes until all RHS origins
            // for this row (including reused old destinations) are resolved.
            charge_call_work(work, affine_count)?;
            let mut representatives = Vec::with_capacity(width.checked_add(affine_count)?);
            representatives.resize(width, None);
            let mut cells = Vec::with_capacity(width);
            let mut aliases = Vec::new();
            for (axis, source) in changes.iter().enumerate() {
                let old = match source {
                    Some(ParallelScalarSource::Literal(value)) => {
                        cells.push(value.clone());
                        continue;
                    }
                    Some(ParallelScalarSource::Copy(source)) => *source,
                    Some(ParallelScalarSource::Affine(source, transform)) => {
                        // Append a proven result to the old row, not a
                        // destination. Other RHS origins still refer to the
                        // original authored columns.
                        let growth = if row.len() == row.cells.capacity() { row.len() } else { 0 };
                        charge_call_work(work, growth.saturating_add(1))?;
                        if row.order_mentions(*source) {return None;}
                        let plan = row.prepare_affine(*source, row.get(*source)?, transform, work)?;
                        row.append_affine(plan);
                        representatives.push(None);
                        row.len() - 1
                    }
                    None => axis,
                };
                let origin = row.canonical_axis(old);
                let domain = Rc::clone(&row[old]);
                if let Some(representative) = representatives[origin] {
                    aliases.push((axis, representative));
                } else {
                    representatives[origin] = Some(axis);
                }
                cells.push(domain);
            }
            // A copy denotes the old origin even when its original
            // coordinate was overwritten. Rebase any surviving affine
            // class on the first of its new representatives.
            let mut affine=Vec::new();
            for class in row.affine_classes() {
                let lookup = (usize::BITS - class.members.len().leading_zeros()) as usize;
                charge_call_work(work, representatives.len().saturating_mul(lookup.saturating_add(1)))?;
                let mut surviving = representatives.iter().enumerate().filter_map(|(old, new)| {
                    new.filter(|_| class.contains(old)).map(|new| (new, old))
                }).collect::<Vec<_>>();
                let levels = (usize::BITS - surviving.len().leading_zeros()) as usize;
                charge_call_work(work, surviving.len().saturating_mul(
                    levels.saturating_add(lookup.saturating_mul(2)).saturating_add(8)))?;
                surviving.sort_unstable_by_key(|&(new, _)| new);
                match surviving.as_slice() {
                    [(anchor, basis), members @ ..] if !members.is_empty() => {
                        let members = members.iter().map(|&(member, old)| {
                            Some((member, class.between(*basis, old)?))
                        }).collect::<Option<_>>()?;
                        affine.push(Rc::new(IntegerAffineAxes { anchor:*anchor,members }));
                    }
                    _ => {}
                }
            }
            affine.sort_unstable_by_key(|class|class.anchor);
            // Relate only surviving old values, using the same recipient
            // representatives as exact copies. The old system was closed,
            // so dropping a slot with no surviving owner is a projection,
            // not a promise about the new value stored there.
            if row.symbolic_order() {
                let axes=representatives.iter().enumerate().filter_map(|(old, &new)|
                    new.map(|new|(old,new,BigInt::default()))).collect::<Vec<_>>();
                let orders=row.project_orders(&axes,work)?;
                if affine.iter().any(|class| orders.iter().any(
                    |edge|class.contains(edge.left)||class.contains(edge.right))) {
                    return None;
                }
                row.order_facts=(!orders.is_empty()).then(||Rc::new(orders));
            }
            row.cells = cells;
            row.affine = (!affine.is_empty()).then(||Rc::new(affine));
            row.equal_axes = (!aliases.is_empty()).then(|| Rc::new(aliases));
            // The proof is attached to the pre-write local bindings only.
            row.closed_radix = None;
        }
        Some(self)
    }
}
#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn simultaneous_overwrite_rebases_to_the_first_surviving_affine_coordinate() {
    let range = |first: i32, last: i32| {
        Rc::new(IntegerSet::closed_interval(first.into(), last.into()).expect("ordered bounds"))
    };
    let mut row = IntegerRow::new(vec![range(0, 4), range(1, 5), range(2, 6), range(90, 99)]);
    row.replace_affine_component(0,Some(Rc::new(IntegerAffineAxes {
        anchor: 0,
        members: vec![
            (1, Rc::new(IntegerAffineTransform::unit(false, 1.into()))),
            (2, Rc::new(IntegerAffineTransform::unit(false, 2.into()))),
        ],
    })));
    let changes = [
        Some(ParallelScalarSource::Literal(range(0, 0))),
        Some(ParallelScalarSource::Copy(2)),
        Some(ParallelScalarSource::Copy(1)),
        Some(ParallelScalarSource::Copy(2)),
    ];
    let inputs = IntegerInputs(vec![row]).parallel_overwrite(&changes, &mut 0).expect("valid pre-state");
    let [row] = inputs.0.as_slice() else { panic!("one exact row"); };
    let class = row.affine_classes().next().expect("two old members survive");
    assert_eq!(class.anchor, 1);
    assert_eq!(class.members.as_slice(), &[(2, Rc::new(IntegerAffineTransform::unit(false, (-1).into())))]);
    assert_eq!(row.equal_axes(), &[(3, 1)]);
    assert_eq!(&row.cells[..], &[range(0, 0), range(2, 6), range(1, 5), range(2, 6)]);
}


#[cfg(feature = "internal-checker")]
struct ProjectedScalarLocalWrite<'a> {
    destination: &'a ReferenceBindingId,
    rhs: OccurrenceOrdinal,
    ty: &'a ScalarType,
}

#[cfg(feature = "internal-checker")]
fn projected_scalar_local_write(calls: &FunctionCallSites, position: BlockPosition) -> Option<ProjectedScalarLocalWrite<'_>> {
    let (destination, ty, rhs, place) = checked_scalar_assignment(calls, position)?;
    let structure = &calls.structure;
    if !is_integer_type(ty) && *ty != ScalarType::Bool
        || structure.checked_types.expressions.get(&rhs)? != ty
        || structure.checker_contextual_occurrences.contains(&place)
        || structure.checker_contextual_occurrences.contains(&rhs)
    {
        return None;
    }
    // Literal-only writes still use the preexisting assignment path.
    (matches!(calls.prepared_plain_name(rhs), Some(PlainNameIdentity::Lexical(_)))
        || matches!(calls.conditionals.get(&rhs), Some(ConditionalRegion::Value { .. })))
        .then_some(ProjectedScalarLocalWrite { destination, rhs, ty })
}

#[cfg(feature = "internal-checker")]
fn apply_projected_scalar_local_write(
    calls: &FunctionCallSites, roots: &mut IntegerRoots<'_>, path: IntegerInputs, write: ProjectedScalarLocalWrite<'_>,
) -> Option<IntegerInputs> {
    let (destination, destination_ty) = roots.lookup(write.destination)?;
    if destination < roots.parameters || destination_ty != write.ty { return None; }
    let structure = &calls.structure;
    let operand = |roots: &IntegerRoots<'_>, expression, literal| {
        if structure.checked_types.expressions.get(&expression)? != write.ty
            || structure.checker_contextual_occurrences.contains(&expression)
        {
            return None;
        }
        if literal {
            if let Some(value) = scalar_call_literal(structure, expression, write.ty, true) {
                return Some(ParallelScalarSource::Literal(Rc::new(IntegerSet::singleton(value))));
            }
        }
        let PlainNameIdentity::Lexical(source) = calls.prepared_plain_name(expression)? else { return None; };
        let (axis, ty) = roots.lookup(source)?;
        (ty == write.ty).then_some(ParallelScalarSource::Copy(axis))
    };
    let overwrite = |roots: &mut IntegerRoots<'_>, path: IntegerInputs, value| {
        let width = roots.axes.len();
        let work = roots.ordinary_local_work.get_or_insert(0);
        charge_call_work(work, width.saturating_add(1))?;
        let mut changes = (0..width).map(|_| None).collect::<Vec<_>>();
        changes[destination] = Some(value);
        // Rebuild equality using the old coordinates; the unchanged formal
        // entry and the destination's prior aliases retain their own domains.
        path.parallel_overwrite(&changes, work)
    };
    if !matches!(calls.conditionals.get(&write.rhs), Some(ConditionalRegion::Value { .. })) {
        let value = operand(roots, write.rhs, false)?;
        return overwrite(roots, path, value);
    }

    let lanes = ordinary_scalar_conditional_lanes(calls, roots, path, write.rhs, false)?;
    let mut joined = IntegerInputs::default();
    for (arm, block) in lanes {
        if arm.is_unreachable() { continue; }
        let leaf = checked_conditional_scalar_leaf(structure, block)?;
        let value = operand(roots, leaf, true)?;
        let mut updated = overwrite(roots, arm, value)?;
        charge_call_work(roots.ordinary_local_work.get_or_insert(0), updated.0.len())?;
        joined.0.append(&mut updated.0);
    }
    Some(joined)
}

#[cfg(feature = "internal-checker")]
fn ordinary_scalar_conditional_lanes(
    calls: &FunctionCallSites, roots: &mut IntegerRoots<'_>, path: IntegerInputs, source: OccurrenceOrdinal,
    fresh_binding: bool,
) -> Option<[(IntegerInputs, BlockOrdinal); 2]> {
    let ConditionalRegion::Value { condition, then_block, else_block, resume, .. } =
        calls.conditionals.get(&source)? else { return None; };
    let structure = &calls.structure;
    charge_call_work(roots.ordinary_local_work.get_or_insert(0), 8)?;
    if *resume != source || structure.checked_types.expressions.get(condition)? != &ScalarType::Bool
        || structure.checker_contextual_occurrences.contains(condition)
    {
        return None;
    }
    let predicate = structure.checker_branches.get(condition)?;
    match predicate {
        CheckerPredicate::Boolean(_) => {}
        CheckerPredicate::Integer(_) => plain_conditional_integer_operands(structure, *condition)?,
        _ => return None,
    }
    // Detached entries are outside both transfer profiles. The overwrite
    // path retains its existing ban on any affine relation.
    charge_call_work(roots.ordinary_local_work.get_or_insert(0), path.0.len())?;
    let mut affine = false;
    for row in &path.0 {
        if row.entry.is_some() { return None; }
        affine |= row.affine.is_some();
    }
    if affine {
        if !fresh_binding { return None; }
        // Fresh storage only appends an axis. The fully metered cut
        // propagates a restriction to linked members before either arm reads.
        let work = roots.ordinary_local_work.get_or_insert(0);
        return match predicate {
            CheckerPredicate::Boolean(true) => Some([(path, *then_block), (IntegerInputs::default(), *else_block)]),
            CheckerPredicate::Boolean(false) => Some([(IntegerInputs::default(), *then_block), (path, *else_block)]),
            CheckerPredicate::Integer(predicate) => {
                let axis = *roots.by_binding.get(&predicate.binding)?;
                if roots.axes.get(axis)?.1 != &predicate.ty { return None; }
                let relation = IntegerRelation::from_operator(&predicate.operator)?;
                let [failing, passing] = path.ordinary_atom(
                    OrdinaryIntegerAtom::Literal(axis, relation, &predicate.bound), [true, true], work,
                )?;
                Some([(passing, *then_block), (failing, *else_block)])
            }
            _ => None,
        };
    }
    path.charge_projected_integer_directive(roots, predicate)?;
    let (passing, failing, _) = path.split(roots, predicate)?;
    Some([(passing, *then_block), (failing, *else_block)])
}

#[cfg(feature = "internal-checker")]
fn bind_enum_match_value(
    roots: &mut IntegerRoots<'_>, path: IntegerInputs,
    transfer: &super::runtime_enum_match::MatchTransfer<ReferenceBindingId>, ty: &ScalarType,
) -> Option<IntegerInputs> {
    use super::runtime_enum_match::{MatchAddend, MatchCondition, MatchLane, MatchTransfer, MatchValue};
    if !is_integer_type(ty) { return None; }
    charge_call_work(roots.ordinary_local_work.get_or_insert(0), path.0.len().saturating_add(1))?;
    if path.0.iter().any(|row| row.affine.is_some() || row.entry.is_some()) { return None; }

    let install = |roots: &mut IntegerRoots<'_>, mut lane: IntegerInputs, value: &MatchValue<ReferenceBindingId>| {
        if lane.is_unreachable() { return Some(lane); }
        charge_ordinary_scalar_append(roots, &lane)?;
        match value {
            MatchValue::Literal(value) => lane.append_local(IntegerSet::singleton(value)),
            MatchValue::Copy(binding) => {
                let (axis, source_ty) = roots.lookup(binding)?;
                if source_ty != ty { return None; }
                lane.append_ordinary_copy(axis, roots)?;
            }
            MatchValue::WrappingAdd { source, offset } => {
                let operation = AuthoredIntegerOperation::WrappingAdd;
                let right = (Some(offset), None);
                let left = match source {
                    MatchAddend::Literal(value) => (Some(value), None),
                    MatchAddend::Copy(binding) => {
                        let (axis, source_ty) = roots.lookup(binding)?;
                        if source_ty != ty { return None; }
                        charge_call_work(roots.ordinary_local_work.get_or_insert(0), lane.0.len())?;
                        if lane.0.iter().any(|row| row.get(axis).is_none_or(|domain| domain.singleton_value().is_none())) {
                            return append_wrapped_match_axis(roots, lane, axis, ty, offset);
                        }
                        (None, Some(axis))
                    }
                };
                lane.append_ordinary_calculation(operation, left, right, ty,
                    &mut roots.ordinary_local_work, &mut roots.affine_work)?;
            }
        }
        Some(lane)
    };
    let install_lane = |roots: &mut IntegerRoots<'_>, mut rows: IntegerInputs, lane: &MatchLane<ReferenceBindingId>, guard| {
        if let Some(history) = roots.callable_history {
            history.borrow_mut().append_match_lane(&mut rows, guard, lane.arm_scope)?;
        }
        install(roots, rows, &lane.output)
    };
    match transfer {
        MatchTransfer::Value { lane, guard } => install_lane(roots, path, lane, *guard),
        MatchTransfer::Select { condition_span, condition, yes, no } => {
            // Keep the selector coordinate and its equalities on every cut row.
            let one = BigInt::from(1);
            let (binding, ty, relation, bound) = match condition {
                MatchCondition::Boolean(binding) => (binding, &ScalarType::Bool,
                    IntegerRelation::from_operator(&BinaryOperator::Equal)?, &one),
                MatchCondition::Integer { binding, ty, relation, bound } if is_integer_type(ty) =>
                    (binding, ty, *relation, bound),
                MatchCondition::Integer { .. } => return None,
            };
            let (axis, checked_ty) = roots.lookup(binding)?;
            if checked_ty != ty { return None; }
            let [no_path, yes_path] = path.ordinary_atom(
                OrdinaryIntegerAtom::Literal(axis, relation, bound),
                [true, true], roots.ordinary_local_work.get_or_insert(0),
            )?;
            let mut joined = install_lane(roots, yes_path, yes, Some((*condition_span, true)))?;
            let mut no_path = install_lane(roots, no_path, no, Some((*condition_span, false)))?;
            append_ordinary_scalar_lane(roots, &mut joined, &mut no_path)?;
            Some(joined)
        }
    }
}

/// A fitted fixed-width addend can cross one endpoint at most. Retain
/// each exact preimage row, then append its corresponding affine result.
#[cfg(feature = "internal-checker")]
fn append_wrapped_match_axis(
    roots: &mut IntegerRoots<'_>, path: IntegerInputs, axis: usize, ty: &ScalarType, offset: &BigInt,
) -> Option<IntegerInputs> {
    use num_bigint::Sign;
    let (min, max) = super::typecheck::integer_bounds(ty)?;
    if offset < &min || offset > &max { return None; }
    if offset.sign() == Sign::NoSign {
        let mut path = path;
        path.append_ordinary_copy(axis, roots)?;
        return Some(path);
    }
    let width = &max - &min + BigInt::from(1);
    let (bound, comparison, wrapped) = if offset.sign() == Sign::Plus {
        (&max - offset, BinaryOperator::LessEqual, offset - &width)
    } else {
        (&min - offset, BinaryOperator::GreaterEqual, offset + &width)
    };
    let relation = IntegerRelation::from_operator(&comparison)?;
    let [wrapped_path, plain_path] = path.ordinary_atom(
        OrdinaryIntegerAtom::Literal(axis, relation, &bound), [true, true],
        roots.ordinary_local_work.get_or_insert(0),
    )?;
    let mut joined = IntegerInputs::default();
    for (mut lane, offset) in [(plain_path, offset.clone()), (wrapped_path, wrapped)] {
        if lane.is_unreachable() { continue; }
        charge_ordinary_scalar_append(roots, &lane)?;
        let transform = Rc::new(IntegerAffineTransform { reflected: false, offset });
        let work = roots.ordinary_local_work.get_or_insert(0);
        for row in &mut lane.0 {
            let domain = row.get(axis)?;
            // The cut establishes fit; recheck with the canonical affine
            // domain contract before any piece can survive.
            transform.fits(domain, &min, &max)?;
            let plan = row.prepare_affine(axis, domain, &transform, work)?;
            if matches!(&plan, AffineAppend::Member { .. }) {
                roots.affine_work.get_or_insert(0);
            }
            row.append_affine(plan);
        }
        append_ordinary_scalar_lane(roots, &mut joined, &mut lane)?;
    }
    Some(joined)
}

#[cfg(feature = "internal-checker")]
fn charge_ordinary_scalar_append(roots: &mut IntegerRoots<'_>, path: &IntegerInputs) -> Option<()> {
    // Appending fresh storage can grow the entire row cell vector.
    let work = roots.ordinary_local_work.get_or_insert(0);
    for row in &path.0 { charge_call_work(work, row.len().saturating_add(1))?; }
    Some(())
}

#[cfg(feature = "internal-checker")]
fn append_ordinary_scalar_lane(
    roots: &mut IntegerRoots<'_>, joined: &mut IntegerInputs, lane: &mut IntegerInputs,
) -> Option<()> {
    let total = joined.0.len().checked_add(lane.0.len())?;
    let relocated = if total > joined.0.capacity() { joined.0.len() } else { 0 };
    charge_call_work(roots.ordinary_local_work.get_or_insert(0), lane.0.len().saturating_add(relocated))?;
    joined.0.append(&mut lane.0);
    Some(())
}

// Applies only to the result-oblivious, closed checker corridor. Each
// evaluated branch is authenticated from the original occurrence table.
#[cfg(feature = "internal-checker")]
fn mixed_float_guard_formal(calls: &FunctionCallSites, condition: OccurrenceOrdinal) -> bool {
    let Some(super::reference::CheckerOrdinaryBoolean::PureFloatThreshold { input, ty }) =
        calls.structure.checker_ordinary_booleans.get(&condition) else { return false; };
    calls.boundary.checker_parameter_bindings.as_deref().is_some_and(|bindings| {
        bindings.iter().zip(&calls.boundary.parameters)
            .any(|(binding, parameter)| binding == input && &parameter.ty == ty)
    })
}

#[cfg(feature = "internal-checker")]
pub(super) fn has_mixed_float_guard_root_shape(calls: &FunctionCallSites) -> bool {
    // Arbitrary effects, mutable storage in the caller, unsafe access, and
    // callbacks remain in the incumbent lane unless independently analyzed.
    calls.checker_returns_unit()
        && calls.boundary.parameters.iter().any(|parameter| matches!(parameter.ty, ScalarType::F32 | ScalarType::F64))
        && calls.boundary.parameters.iter().any(|parameter| is_integer_type(&parameter.ty))
        && calls.boundary.parameters.iter().all(|parameter|
            is_integer_type(&parameter.ty) || matches!(parameter.ty, ScalarType::F32 | ScalarType::F64))
        && calls.arms.is_empty() && calls.boundary.generics.is_empty() && calls.contextual_formal().is_none()
        && calls.allocation_length_calls.is_empty() && calls.assignments.is_empty()
        && calls.callable_escapes.is_empty() && calls.structure.module_storage_uses.is_empty()
        && calls.structure.blocks.iter().all(|block| !block.unsafe_context)
}

#[cfg(feature = "internal-checker")]
pub(super) fn supports_mixed_float_guard_root(calls: &FunctionCallSites, plan: &MixedGuardPlan) -> bool {
    has_mixed_float_guard_root_shape(calls)
        && calls.call_occurrences.iter().all(|site| calls.structure.checker_directives.contains_key(&site.ordinal)
            || plan.readonly_bool_calls.contains(&site.ordinal))
        && calls.structure.checker_direct_targets.keys().all(|site| plan.readonly_bool_calls.contains(site))
        && calls.conditionals.values().any(|region| matches!(region, ConditionalRegion::Value { condition, .. }
            if mixed_float_guard_formal(calls, *condition) || plan.readonly_bool_calls.contains(condition)))
}

#[cfg(feature = "internal-checker")]
pub(super) fn search_mixed_float_guard_root(
    calls: &FunctionCallSites, plan: &MixedGuardPlan, work: &std::cell::Cell<usize>,
) -> Option<CallableHistoryCompletion> {
    if !supports_mixed_float_guard_root(calls, plan) { return None; }
    search_callable_history_frame(calls, IntegerRequirementEntry::Arbitrary, work, None, false,
        HistoryFrameEffects::MixedFloatGuards(plan), None, |_, _| None).map(|(completion, _)| completion)
}

#[cfg(feature = "internal-checker")]
fn bind_closed_integer_conditional_local(
    calls: &FunctionCallSites, roots: &mut IntegerRoots<'_>, path: IntegerInputs,
    source: OccurrenceOrdinal, ty: &ScalarType,
) -> Option<IntegerInputs> {
    if !is_integer_type(ty) { return None; }
    let structure = &calls.structure;
    let tracker = roots.callable_history?;
    let mut joined = IntegerInputs::default();
    let mut pending = vec![(source, path)];
    while let Some((source, mut path)) = pending.pop() {
        if path.is_unreachable() { continue; }
        charge_call_work(roots.ordinary_local_work.get_or_insert(0), 1)?;
        if path.0.iter().any(IntegerRow::has_closed_radix) {
            path = path.close_radix_rows(false, roots.ordinary_local_work.get_or_insert(0))?;
        }
        if path.is_unreachable() { continue; }
        if structure.checked_types.expressions.get(&source)? != ty
            || structure.checker_contextual_occurrences.contains(&source)
        { return None; }
        if let Some(ConditionalRegion::Value { condition, then_block, else_block, resume, .. }) =
            calls.conditionals.get(&source)
        {
            let parent = OccurrenceParent::Expression(source);
            if *resume != source || structure.checked_types.expressions.get(condition)? != &ScalarType::Bool
                || structure.checker_contextual_occurrences.contains(condition)
                || structure.edges.get(&(parent, OccurrenceEdge::Condition)) != Some(&OccurrenceNode::Expression(*condition))
                || structure.edges.get(&(parent, OccurrenceEdge::ThenBranch)) != Some(&OccurrenceNode::Block(*then_block))
                || structure.edges.get(&(parent, OccurrenceEdge::ElseBranch)) != Some(&OccurrenceNode::Block(*else_block))
            { return None; }
            let readonly_call = roots.mixed_guard_plan.is_some_and(|plan| plan.readonly_bool_calls.contains(condition));
            let [mut no, mut yes] = if readonly_call || (roots.mixed_guard_plan.is_some() && mixed_float_guard_formal(calls, *condition)) {
                // These exact typed guards return without writes or authored effects.
                // Both normal-return outcomes are retained; no failure witness is
                // published from this overapproximation.
                charge_call_work(roots.ordinary_local_work.get_or_insert(0), path.0.len())?;
                if readonly_call {
                    let span = calls.occurrences.get(condition.0)?.span;
                    let mut history = tracker.borrow_mut();
                    let call = history.boundary(span, false);
                    let returned = history.boundary(span, true);
                    history.charge(path.0.len().saturating_mul(2))?;
                    for row in &mut path.0 {
                        history.append(row, call);
                        history.append(row, returned);
                    }
                }
                [IntegerInputs(path.0.clone()), path]
            } else if let Some(rows) = path.callable_compound_branch(calls, *condition, roots, [true, true])? {
                rows
            } else if let Some(rows) = path.ordinary_predicate_at(structure, *condition, roots, [true, true])? {
                rows
            } else {
                let predicate = structure.checker_branches.get(condition)?;
                path.charge_projected_integer_directive(roots, predicate)?;
                let (yes, no, _) = path.split(roots, predicate)?;
                [no, yes]
            };
            let span = calls.occurrences.get(condition.0)?.span;
            let mut tracker = tracker.borrow_mut();
            tracker.append_rows(&mut yes, span, true)?;
            tracker.append_rows(&mut no, span, false)?;
            for (block, branch) in [(*else_block, no), (*then_block, yes)] {
                if branch.is_unreachable() { continue; }
                let region = structure.blocks.get(block.0)?;
                let [item] = region.items.as_slice() else { return None; };
                let BlockItemKind::FinalOutput(slot) = item.kind else { return None; };
                if region.unsafe_context || slot.output != 0
                    || structure.edges.get(&(OccurrenceParent::Block(block), OccurrenceEdge::FinalOutput { item: slot.item, output: 0 }))
                        != Some(&OccurrenceNode::Expression(slot.expression))
                { return None; }
                pending.push((slot.expression, branch));
            }
            continue;
        }
        charge_ordinary_scalar_append(roots, &path)?;
        if let Some(literal) = scalar_call_literal(structure, source, ty, false) {
            path.append_local(IntegerSet::singleton(literal));
        } else if let Some((operator, operands)) = structure.checker_integer_final_operations.get(&source) {
            let operation = AuthoredIntegerOperation::checked(operator)?;
            let operand = |occurrence: OccurrenceOrdinal| {
                if structure.checked_types.expressions.get(&occurrence)? != ty { return None; }
                if let Some(literal) = scalar_call_literal(structure, occurrence, ty, false) {
                    return Some((Some(literal), None));
                }
                let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(occurrence)? else { return None; };
                let (axis, actual) = roots.lookup(binding)?;
                (actual == ty).then_some((None, Some(axis)))
            };
            let left = operand(operands[0])?;
            let right = operand(operands[1])?;
            path.append_ordinary_calculation(operation, left, right, ty,
                &mut roots.ordinary_local_work, &mut roots.affine_work)?;
        } else {
            let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(source)? else { return None; };
            let (axis, actual) = roots.lookup(binding)?;
            if actual != ty { return None; }
            path.append_ordinary_copy(axis, roots)?;
        }
        append_ordinary_scalar_lane(roots, &mut joined, &mut path)?;
    }
    Some(joined)
}

#[cfg(feature = "internal-checker")]
fn bind_conditional_scalar_local(
    calls: &FunctionCallSites, roots: &mut IntegerRoots<'_>, path: IntegerInputs,
    source: OccurrenceOrdinal, ty: &ScalarType,
) -> Option<IntegerInputs> {
    let structure = &calls.structure;
    let mut joined = IntegerInputs::default();
    for (mut arm, block) in ordinary_scalar_conditional_lanes(calls, roots, path, source, true)? {
        if arm.is_unreachable() { continue; }
        let leaf = checked_conditional_scalar_leaf(structure, block)?;
        if structure.checked_types.expressions.get(&leaf)? != ty
            || structure.checker_contextual_occurrences.contains(&leaf)
        {
            return None;
        }
        charge_ordinary_scalar_append(roots, &arm)?;
        if let Some(value) = scalar_call_literal(structure, leaf, ty, true) {
            arm.append_local(IntegerSet::singleton(value));
        } else {
            let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(leaf)? else { return None; };
            let (axis, source_ty) = roots.lookup(binding)?;
            if source_ty != ty { return None; }
            arm.append_ordinary_copy(axis, roots)?;
        }
        append_ordinary_scalar_lane(roots, &mut joined, &mut arm)?;
    }
    Some(joined)
}

#[cfg(feature = "internal-checker")]
fn plain_conditional_integer_operands(structure: &OccurrenceStructure, condition: OccurrenceOrdinal) -> Option<()> {
    for edge in [OccurrenceEdge::BinaryLeft, OccurrenceEdge::BinaryRight] {
        let OccurrenceNode::Expression(operand) = structure.edges.get(&(
            OccurrenceParent::Expression(condition), edge,
        ))? else { return None; };
        if structure.checker_contextual_occurrences.contains(operand) { return None; }
    }
    Some(())
}

#[cfg(feature = "internal-checker")]
fn checked_conditional_scalar_leaf(structure: &OccurrenceStructure, block: BlockOrdinal) -> Option<OccurrenceOrdinal> {
    let block = structure.blocks.get(block.0)?;
    let [item] = block.items.as_slice() else { return None; };
    let BlockItemKind::FinalOutput(slot) = &item.kind else { return None; };
    (slot.output == 0 && block.final_outputs().nth(1).is_none()).then_some(slot.expression)
}

#[cfg(feature = "internal-checker")]
pub(super) fn exact_lexical_scalar_assignment_members(
    calls: &FunctionCallSites, position: BlockPosition,
) -> Option<Vec<(&ReferenceBindingId, &ScalarType, OccurrenceOrdinal, OccurrenceOrdinal)>> {
    let group = calls.assignments.get(&(position.block, position.item))?;
    let count = group.destinations().len();
    if count == 0 || group.rhs_evaluations().len() != count || group.projected_outputs().len() != 0 {
        return None;
    }
    group.destinations().zip(group.rhs_evaluations()).enumerate().map(|(index, (destination, rhs))| {
        let place = destination.destination;
        if destination.position != index || rhs.position != index
            || calls.structure.checker_contextual_occurrences.contains(&place)
            || calls.structure.checker_contextual_occurrences.contains(&rhs.expression)
        {
            return None;
        }
        let DirectDestinationIdentity::Existing(binding) = calls.prepared_direct_destination(place)? else { return None; };
        let AssignmentReplacement::Resolved(ty) = &destination.replacement else { return None; };
        ((is_integer_type(ty) || *ty == ScalarType::Bool)
            && calls.structure.checked_types.expressions.get(&rhs.expression) == Some(ty))
            .then_some((binding, ty, rhs.expression, place))
    }).collect()
}

#[cfg(feature = "internal-checker")]
impl ExactLexicalAssignment {
    fn new(calls: &FunctionCallSites, roots: &mut IntegerRoots<'_>, position: BlockPosition, path: &IntegerInputs) -> Option<Self> {
        let authored = exact_lexical_scalar_assignment_members(calls, position)?;
        let [row] = path.0.as_slice() else { return None; };
        if row.affine.is_some() || row.entry.is_some() { return None; }

        let width = roots.axes.len();
        let mut distinct = vec![false; width];
        charge_call_work(roots.ordinary_local_work.get_or_insert(0),
            width.saturating_add(authored.len().saturating_mul(8)))?;
        let mut members = Vec::with_capacity(authored.len());
        for (binding, expected, rhs, _) in authored {
            let (axis, ty) = roots.lookup(binding)?;
            // This cursor already proved a singleton, non-projected row.
            // The formal is a local by-value cell, not the caller's place.
            // Staging retains earlier copies and all original RHS values.
            if (axis < roots.parameters && !is_integer_type(ty))
                || ty != expected || std::mem::replace(distinct.get_mut(axis)?, true)
            { return None; }
            row.get(axis)?.singleton_value()?;
            members.push((axis, rhs));
        }
        let evaluated = Vec::with_capacity(members.len());
        Some(Self { members, evaluated, width })
    }

    fn next(&self) -> Option<(usize, OccurrenceOrdinal)> {
        self.members.get(self.evaluated.len()).copied()
    }

    fn advance<'a>(
        &mut self, calls: &'a FunctionCallSites, roots: &mut IntegerRoots<'_>, path: &IntegerInputs,
    ) -> Option<ExactAssignmentProgress<'a>> {
        let [row] = path.0.as_slice() else { return None; };
        if roots.axes.len() != self.width || row.affine.is_some() || row.entry.is_some() { return None; }
        while let Some((axis, rhs)) = self.next() {
            if matches!(calls.conditionals.get(&rhs), Some(ConditionalRegion::Value { .. })) {
                let (arm, condition, chosen) = exact_conditional_value_arm(calls, roots, row, rhs)?;
                trace_exact_value_arm(calls, roots, condition, chosen)?;
                return Some(ExactAssignmentProgress::ValueArm(arm));
            }
            let &(_, ty) = roots.axes.get(axis)?;
            if calls.structure.checker_direct_targets.contains_key(&rhs) {
                let expected = calls.structure.checked_types.expressions.get(&rhs)?;
                if !is_integer_type(expected) || ty != expected { return None; }
                return Some(ExactAssignmentProgress::Call { occurrence: rhs, ty: expected });
            }
            let value = exact_returning_local_write_value(calls, roots, row, rhs, ty)?;
            self.evaluated.push((axis, value));
        }
        Some(ExactAssignmentProgress::Done)
    }

    fn store(self, roots: &mut IntegerRoots<'_>, mut path: IntegerInputs) -> Option<IntegerInputs> {
        if self.members.len() != self.evaluated.len() || self.width != roots.axes.len() { return None; }
        let work = roots.ordinary_local_work.get_or_insert(0);
        if self.evaluated.len() == 1 {
            let (axis, value) = self.evaluated.into_iter().next()?;
            let [row] = path.0.as_mut_slice() else { return None; };
            if row.affine.is_some() || row.entry.is_some() { return None; }
            row.get(axis)?.singleton_value()?;
            charge_call_work(work, 4usize.saturating_add(row.equal_axes().len().saturating_mul(3)))?;
            row.overwrite(axis, value, false);
            return Some(path);
        }
        let mut changes = (0..self.width).map(|_| None).collect::<Vec<_>>();
        for (axis, value) in self.evaluated {
            changes[axis] = Some(ParallelScalarSource::Literal(value));
        }
        path.parallel_overwrite(&changes, work)
    }
}

#[cfg(feature = "internal-checker")]
enum ExactAssignmentResume<'a> {
    Live(IntegerBlockCursor),
    Suspended(IntegerBlockCursor, ExactCallEffect<'a>),
}

#[cfg(feature = "internal-checker")]
fn resume_exact_assignment<'a>(
    calls: &'a FunctionCallSites, roots: &mut IntegerRoots<'_>, mut assignment: ExactLexicalAssignment, path: IntegerInputs,
    block: BlockOrdinal, next: usize, depth: usize, mut branches: Vec<IntegerBranchFrame>,
    terminal: Vec<(BlockOrdinal, IntegerInputs, usize)>, guard: Option<OrdinaryGuard>,
) -> Option<ExactAssignmentResume<'a>> {
    if guard.is_some() { return None; }
    match assignment.advance(calls, roots, &path)? {
        ExactAssignmentProgress::Done => {
            let path = assignment.store(roots, path)?;
            Some(ExactAssignmentResume::Live(IntegerBlockCursor {
                block, next, depth, path, branches, terminal, guard, assignment_call: None,
            }))
        }
        ExactAssignmentProgress::ValueArm(arm) => {
            let scope_depth = roots.axes.len();
            branches.push(IntegerBranchFrame {
                block, next, depth, axis: None, keep_arm_rows: false, alternate: None, first: None,
                value_assignment: Some(ExactValueAssignment { pending: assignment, arm, scope_depth }),
            });
            Some(ExactAssignmentResume::Live(IntegerBlockCursor {
                block: arm, next: 0, depth: scope_depth, path, branches, terminal, guard, assignment_call: None,
            }))
        }
        ExactAssignmentProgress::Call { occurrence, ty } => {
            charge_call_work(roots.ordinary_local_work.get_or_insert(0), 1)?;
            let cursor = IntegerBlockCursor {
                block, next, depth, path, branches, terminal, guard,
                assignment_call: Some(PendingAssignmentCall::Exact(ExactAssignmentCall { assignment, occurrence, ready: false })),
            };
            Some(ExactAssignmentResume::Suspended(cursor, ExactCallEffect::AssignmentScalar { call: occurrence, ty }))
        }
    }
}

#[cfg(feature = "internal-checker")]
fn exact_conditional_value_arm(
    calls: &FunctionCallSites, roots: &mut IntegerRoots<'_>, row: &IntegerRow, rhs: OccurrenceOrdinal,
) -> Option<(BlockOrdinal, OccurrenceOrdinal, bool)> {
    use super::reference::CheckerOrdinaryBoolean;
    let structure = &calls.structure;
    let ConditionalRegion::Value { condition, then_block, else_block, resume, .. } = calls.conditionals.get(&rhs)?
        else { return None; };
    charge_call_work(roots.ordinary_local_work.get_or_insert(0), 8)?;
    if *resume != rhs || structure.checked_types.expressions.get(condition)? != &ScalarType::Bool
        || structure.checker_contextual_occurrences.contains(condition)
    {
        return None;
    }
    let choose = match structure.checker_branches.get(condition) {
        Some(CheckerPredicate::Boolean(value)) => *value,
        Some(CheckerPredicate::Integer(predicate)) => {
            plain_conditional_integer_operands(structure, *condition)?;
            let (axis, axis_ty) = roots.lookup(&predicate.binding)?;
            if axis_ty != &predicate.ty { return None; }
            let value = row.get(axis)?.singleton_value()?;
            IntegerRelation::from_operator(&predicate.operator)?.accepts(value.cmp(&predicate.bound))
        }
        None => {
            let CheckerOrdinaryBoolean::Binding(binding) = structure.checker_ordinary_booleans.get(condition)?
                else { return None; };
            let (axis, axis_ty) = roots.lookup(binding)?;
            if *axis_ty != ScalarType::Bool { return None; }
            bool_result_lane(row.get(axis)?.singleton_value()?)? == 1
        }
        _ => return None,
    };
    Some((if choose { *then_block } else { *else_block }, *condition, choose))
}

#[cfg(feature = "internal-checker")]
fn trace_exact_value_arm(
    calls: &FunctionCallSites, roots: &IntegerRoots<'_>, condition: OccurrenceOrdinal, chosen: bool,
) -> Option<()> {
    if let Some((source, trace)) = &roots.startup_trace {
        let at = calls.occurrences.get(condition.0)?.span;
        trace.try_borrow_mut().ok()?.branch(wosy_syntax::SourceSpan::new((*source).clone(), at), chosen)?;
    }
    Some(())
}

#[cfg(feature = "internal-checker")]
fn exact_returning_local_write_value(
    calls: &FunctionCallSites, roots: &mut IntegerRoots<'_>, row: &IntegerRow,
    rhs: OccurrenceOrdinal, ty: &ScalarType,
) -> Option<Rc<IntegerSet>> {
    let structure = &calls.structure;
    let selected = if matches!(calls.conditionals.get(&rhs), Some(ConditionalRegion::Value { .. })) {
        let (arm, _, _) = exact_conditional_value_arm(calls, roots, row, rhs)?;
        checked_conditional_scalar_leaf(structure, arm)?
    } else {
        rhs
    };
    if structure.checked_types.expressions.get(&selected)? != ty
        || structure.checker_contextual_occurrences.contains(&selected)
    {
        return None;
    }
    if let Some(value) = scalar_call_literal(structure, selected, ty, true) {
        return Some(Rc::new(IntegerSet::singleton(value)));
    }
    if *ty == ScalarType::Bool {
        if let Some(CheckerPredicate::Integer(predicate)) = structure.checker_simple_bool_values.get(&selected) {
            plain_conditional_integer_operands(structure, selected)?;
            let (axis, input_ty) = roots.lookup(&predicate.binding)?;
            if input_ty != &predicate.ty { return None; }
            charge_call_work(roots.ordinary_local_work.get_or_insert(0), 1)?;
            let left = row.get(axis)?.singleton_value()?;
            let accepted = IntegerRelation::from_operator(&predicate.operator)?.accepts(left.cmp(&predicate.bound));
            return Some(Rc::new(IntegerSet::singleton(&BigInt::from(u8::from(accepted)))));
        }
    }
    if let Some(recipe) = structure.checker_exact_integer_values.get(&selected) {
        // Both direct and selected RHSs have prepared typed input tapes.
        // The original row is unchanged until all operands finish.
        let value = exact_row_integer_value(calls, roots, row, ty, recipe)?;
        return Some(Rc::new(IntegerSet::singleton(&value)));
    }
    let PlainNameIdentity::Lexical(source) = calls.prepared_plain_name(selected)? else { return None; };
    let (source, source_ty) = roots.lookup(source)?;
    if source_ty != ty { return None; }
    let value = row.get(source)?;
    value.singleton_value()?;
    Some(Rc::clone(value))
}

#[cfg(feature = "internal-checker")]
fn exact_row_integer_value(
    calls: &FunctionCallSites, roots: &mut IntegerRoots<'_>, row: &IntegerRow, ty: &ScalarType,
    recipe: &[super::reference::CheckerExactIntegerStep],
) -> Option<BigInt> {
    use super::reference::CheckerExactIntegerStep as Step;
    if row.affine.is_some() || row.entry.is_some() { return None; }
    charge_call_work(roots.ordinary_local_work.get_or_insert(0), recipe.len())?;
    let (min, max) = super::typecheck::integer_bounds(ty)?;
    let mut stack: Vec<BigInt> = Vec::new();
    for step in recipe {
        let value = match step {
            Step::Literal(value) => value.clone(),
            Step::Local(at) => {
                let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(*at)? else { return None; };
                let (axis, actual) = roots.lookup(binding)?;
                if actual != ty { return None; }
                row.get(axis)?.singleton_value()?.clone()
            }
            Step::Negate => -stack.pop()?,
            Step::Apply(operator) => {
                let right = stack.pop()?;
                let left = stack.pop()?;
                AuthoredIntegerOperation::checked(operator)?.apply(
                    Cow::Owned(left), Cow::Owned(right), &min, &max,
                )?
            }
        };
        if value < min || value > max { return None; }
        stack.push(value);
    }
    if stack.len() != 1 { return None; }
    stack.pop()
}

#[cfg(feature = "internal-checker")]
fn contextual_boolean_source(
    calls: &FunctionCallSites, roots: &IntegerRoots<'_>, rhs: OccurrenceOrdinal,
) -> Option<ParallelScalarSource> {
    if calls.structure.checked_types.expressions.get(&rhs)? != &ScalarType::Bool { return None; }
    if let Some(value) = scalar_call_literal(&calls.structure, rhs, &ScalarType::Bool, true) {
        bool_result_lane(value)?;
        return Some(ParallelScalarSource::Literal(Rc::new(IntegerSet::singleton(value))));
    }
    let PlainNameIdentity::Lexical(source) = calls.prepared_plain_name(rhs)? else { return None; };
    let (axis, ty) = roots.lookup(source)?;
    (*ty == ScalarType::Bool).then_some(ParallelScalarSource::Copy(axis))
}

#[cfg(feature = "internal-checker")]
fn exact_contextual_boolean_value(
    calls: &FunctionCallSites, roots: &IntegerRoots<'_>, row: &IntegerRow, rhs: OccurrenceOrdinal,
) -> Option<Rc<IntegerSet>> {
    match contextual_boolean_source(calls, roots, rhs)? {
        ParallelScalarSource::Literal(value) => Some(value),
        ParallelScalarSource::Affine(..) => None,
        ParallelScalarSource::Copy(axis) => {
            let value = row.get(axis)?;
            bool_result_lane(value.singleton_value()?)?;
            Some(Rc::clone(value))
        }
    }
}

/// Allow detaching exact, by-value Unit formals only. Symbolic entries
/// still use the normal alias and projected-entry rules.
#[cfg(feature = "internal-checker")]
fn checked_exact_unit_formal_literal_write(
    calls: &FunctionCallSites, roots: &mut IntegerRoots<'_>, path: &IntegerInputs,
    axis: usize, rhs: OccurrenceOrdinal, destination: OccurrenceOrdinal,
) -> Option<bool> {
    let [row] = path.0.as_slice() else { return Some(false); };
    let structure = &calls.structure;
    let (_, ty) = roots.axes.get(axis)?;
    if row.entry.is_some()
        || row.has_projected_storage()
        || !is_integer_type(ty)
        || !structure.checker_integer_literals.contains_key(&rhs)
        || structure.checked_types.expressions.get(&rhs) != Some(*ty)
        || structure.checker_contextual_occurrences.contains(&destination)
        || structure.has_ordinary_contextual_places()
        || !structure.module_storage_uses.is_empty()
        || !structure.checker_selected_snapshots.is_empty()
        || !calls.callable_escapes.is_empty()
    {
        return Some(false);
    }
    charge_call_work(roots.ordinary_local_work.get_or_insert(0),
        row.len().saturating_add(structure.blocks.len()))?;
    Some(row.iter().all(|domain| domain.singleton_value().is_some())
        && structure.blocks.iter().all(|block| !block.unsafe_context))
}

fn integer_assignment(
    calls: &FunctionCallSites,
    roots: &IntegerRoots<'_>,
    position: BlockPosition,
    path: &IntegerInputs,
    allow_contextual_local_transfers: impl FnOnce() -> bool,
) -> Option<(usize, Rc<IntegerSet>, OccurrenceOrdinal, OccurrenceOrdinal)> {
    let (binding, replacement, rhs, destination) = checked_scalar_assignment(calls, position)?;
    let (axis, ty) = roots.lookup(binding)?;
    let value = if let Some(value) = calls.structure.checker_integer_literals.get(&rhs) {
        Rc::new(IntegerSet::singleton(value))
    } else {
        if !calls.structure.checker_contextual_occurrences.contains(&destination)
            || (!calls.structure.checker_contextual_occurrences.contains(&rhs) && !allow_contextual_local_transfers())
        {
            return None;
        }
        let PlainNameIdentity::Lexical(source) = calls.prepared_plain_name(rhs)? else { return None; };
        let (source, source_ty) = roots.lookup(source)?;
        if source_ty != replacement {
            return None;
        }
        Rc::clone(path.singleton_axis(source)?.1)
    };
    (ty == replacement).then_some((axis, value, rhs, destination))
}

#[cfg(feature = "internal-checker")]
fn checked_literal_assignment(
    calls: &FunctionCallSites, position: BlockPosition,
) -> Option<(&ReferenceBindingId, &ScalarType, &BigInt)> {
    let (binding, ty, rhs, _) = checked_scalar_assignment(calls, position)?;
    Some((binding, ty, calls.structure.checker_integer_literals.get(&rhs)?))
}

// Verify complete coverage before any stateful call is selected. A known
// declaration alone does not authorize all its uses (e.g. taking its address).
#[cfg(feature = "internal-checker")]
pub(super) fn projected_integer_storage_frame(calls: &FunctionCallSites) -> Option<bool> {
    projected_integer_storage_frame_after_prefix(calls, 0, &HashSet::new(), &HashSet::new()).map(|(state, _)| state)
}

/// Select the exact no-op exit of a Unit function whose only root item
/// is a typed if without else. This does not admit anything in its arm.
#[cfg(feature = "internal-checker")]
pub(super) fn observed_recursive_guard_frontier(calls: &FunctionCallSites, mut recursive_sites: impl Iterator<Item = OccurrenceOrdinal>)
    -> Option<(OccurrenceOrdinal, Vec<OccurrenceOrdinal>)> {
    let root = calls.structure.blocks.get(calls.structure.root.0)?;
    if root.unsafe_context || !calls.checker_returns_unit() || calls.contextual_formal().is_some()
        || !calls.arms.is_empty() || !calls.structure.checker_directives.is_empty()
        || !calls.structure.checker_ordinary_directive_calls.is_empty()
        || !calls.structure.checker_selected_snapshots.is_empty()
        || !calls.boundary.parameters.iter().all(|parameter| is_integer_type(&parameter.ty))
    { return None; }
    let [item] = root.items.as_slice() else { return None; };
    let BlockItemKind::Evaluation { expression } = item.kind else { return None; };
    let ConditionalRegion::Unit { condition, then_block, .. } = calls.conditionals.get(&expression)? else { return None; };
    let arm = calls.structure.blocks.get(then_block.0)?.span;
    let first = recursive_sites.next()?;
    if !std::iter::once(first).chain(recursive_sites).all(|site| calls.occurrences.get(site.0)
        .is_some_and(|occurrence| arm.start <= occurrence.span.start && occurrence.span.end <= arm.end)) { return None; }
    let guard = observed_boolean_inputs(calls, *condition)?;
    Some((*condition,guard.calls))
}

#[cfg(feature = "internal-checker")]
pub(super) fn projected_integer_storage_frame_after_prefix(calls: &FunctionCallSites, prefix: usize,
    prefix_reads: &HashSet<(wosy_syntax::SourceSpan, OccurrenceOrdinal, super::reference::ModuleStorageRole)>, prefix_calls: &HashSet<OccurrenceOrdinal>,
) -> Option<(bool, HashSet<OccurrenceOrdinal>)> {
    use super::reference::ModuleStorageRole;
    if !calls.checker_returns_unit() || calls.contextual_formal().is_some()
        || !calls.arms.is_empty() || !calls.callable_escapes.is_empty()
        || !calls.allocation_length_calls.is_empty()
        || calls.structure.blocks.iter().any(|block| block.unsafe_context)
        || !calls.structure.checker_selected_snapshots.is_empty()
        || !calls.structure.checker_ordinary_directive_calls.is_empty()
        || calls.boundary.parameters.iter().any(|parameter| !is_integer_type(&parameter.ty) && parameter.ty != ScalarType::F32)
    {
        return None;
    }
    let mut covered = std::collections::HashSet::new();
    let mut scalar_calls = prefix_calls.clone();
    let mut writes = false;
    for (ordinal, block) in calls.structure.blocks.iter().enumerate() {
        for (position, item) in block.items.iter().enumerate() {
            if BlockOrdinal(ordinal) == calls.structure.root && position < prefix { continue; }
            match &item.kind {
                BlockItemKind::Assignment { group } => {
                    if let Some((_, at)) = observed_local_float_write(calls, *group) {
                        observed_float_expr_sites(calls, at, |declaration,site,role| {
                            covered.insert((declaration.clone(),site,role));
                        }, |at| { scalar_calls.insert(at); })?;
                        continue;
                    }
                    if let Some((target,rhs)) = observed_f32_array::assignment(calls,*group) {
                        covered.insert((target.declaration.clone(),target.site,ModuleStorageRole::Replace));
                        observed_float_expr_sites(calls,rhs,|declaration,site,role| {
                            covered.insert((declaration.clone(),site,role));
                        },|at| { scalar_calls.insert(at); })?;
                        writes = true;
                        continue;
                    }
                    if let Some(write) = observed_float_struct_write(calls, *group) {
                        covered.insert((write.declaration.clone(), write.place, ModuleStorageRole::Replace));
                        for (_, at) in write.fields {
                            observed_float_expr_sites(calls, at, |declaration,site,role| {
                            covered.insert((declaration.clone(),site,role));
                            }, |at| { scalar_calls.insert(at); })?;
                        }
                        writes = true;
                        continue;
                    }
                    if let Some((target, value)) = observed_float_write(calls, *group) {
                        covered.insert((target.declaration.clone(), target.site, ModuleStorageRole::Replace));
                        match value {
                            ObservedFloatRhs::Field(field) => { covered.insert((field.declaration.clone(), field.site, ModuleStorageRole::Project)); }
                            ObservedFloatRhs::Expression(at) => observed_float_expr_sites(calls, at, |declaration,site,role| {
                            covered.insert((declaration.clone(),site,role));
                            }, |at| { scalar_calls.insert(at); })?,
                            _ => {}
                        }
                        writes = true;
                        continue;
                    }
                    let Some(write) = projected_integer_storage_write(calls, *group) else {
                        let write = observed_integer::write(calls, *group)?;
                        covered.insert((write.place.declaration.clone(), write.place.site, ModuleStorageRole::Replace));
                        write.reads(calls, |declaration,site,role| { covered.insert((declaration.clone(),site,role)); },
                            |at| { scalar_calls.insert(at); })?;
                        writes = true;
                        continue;
                    };
                    let assignment = calls.assignments.get(&(group.block, group.item))?;
                    let [destination] = assignment.destinations().as_slice() else { return None; };
                    let site = if write.index.is_some() {
                        let Some(OccurrenceNode::Place(base)) = calls.structure.edges.get(&(
                            OccurrenceParent::Place(destination.destination), OccurrenceEdge::PlaceBase,
                        )) else { return None; };
                        *base
                    } else { destination.destination };
                    covered.insert((write.declaration.clone(), site, ModuleStorageRole::Replace));
                    writes = true;
                }
                BlockItemKind::Evaluation { expression } => {
                    let condition = match calls.conditionals.get(expression) {
                        Some(ConditionalRegion::Unit { condition, .. }) => condition,
                        Some(ConditionalRegion::Value { condition, .. })
                            if calls.structure.checked_types.expressions.get(expression) == Some(&ScalarType::Unit) => condition,
                        _ => continue,
                    };
                    if let Some(guard) = observed_boolean_inputs(calls, *condition) {
                        covered.extend(guard.reads);
                        scalar_calls.extend(guard.calls);
                    }
                }
                BlockItemKind::Binding(binding) => {
                    let ([receiver], BindingInitialization::Outputs(outputs)) =
                        (binding.receivers(), &binding.initialization) else { return None; };
                    if receiver.contextual_storage.is_some() || !outputs.secondary.is_empty() { return None; }
                    if let Some(read) = projected_integer_storage_read(calls, outputs.primary, &receiver.ty) {
                        if !is_integer_type(&receiver.ty)
                            || !calls.structure.checker_integer_locals.contains_key(&(BlockOrdinal(ordinal), item.position)) { return None; }
                        covered.insert((read.declaration.clone(), read.site, if read.index.is_some() { ModuleStorageRole::Project } else { ModuleStorageRole::Read }));
                    } else if calls.structure.projected_integer_locals.contains_key(&(BlockOrdinal(ordinal), item.position))
                        && observed_integer::sites(calls, outputs.primary, |_,_,_| {}, |_| {}, |_,_| {}).is_some() {
                        observed_integer::sites(calls, outputs.primary, |declaration,site,role| {
                            covered.insert((declaration.clone(),site,role));
                        }, |at| { scalar_calls.insert(at); }, |_,_| {})?;
                    } else if receiver.ty == ScalarType::F32 && calls.structure.projected_f32_locals.contains_key(&(BlockOrdinal(ordinal), item.position)) {
                        observed_float_expr_sites(calls, outputs.primary, |declaration,site,role| {
                            covered.insert((declaration.clone(),site,role));
                        }, |at| { scalar_calls.insert(at); })?;
                    } else if let Some((operand, _, _)) = calls.structure.checker_module_integer_comparisons.get(&outputs.primary) {
                        if receiver.ty != ScalarType::Bool || !calls.structure.checker_module_integer_comparison_locals.contains_key(&(BlockOrdinal(ordinal), item.position)) { return None; }
                        let ty = calls.structure.checked_types.expressions.get(operand)?;
                        let read = projected_integer_storage_read(calls, *operand, ty)?;
                        covered.insert((read.declaration.clone(), read.site, ModuleStorageRole::Read));
                    }
                }
                _ => {}
            }
        }
    }
    for &site in calls.structure.checker_direct_targets.keys() {
        let signature = calls.checked_call_signatures.get(&site)?;
        if !matches!(signature.outputs.outputs.as_slice(),[out] if out.ty == ScalarType::Unit) { continue; }
        for (slot,ty) in signature.parameters.iter().enumerate() {
            if *ty != ScalarType::F32 { continue; }
            let OccurrenceNode::Expression(at) = calls.structure.edges.get(&(
                OccurrenceParent::Expression(site),OccurrenceEdge::CallArgument(slot)))? else { return None; };
            if let Some(place) = observed_f32_array::expression(calls,*at) {
                covered.insert((place.declaration.clone(),place.site,ModuleStorageRole::Project));
            }
        }
    }
    if !calls.structure.module_storage_uses.iter().all(|(declaration, uses)|
        uses.iter().all(|(site, role)| covered.contains(&(declaration.clone(), *site, *role))
            || prefix_reads.contains(&(declaration.clone(), *site, *role)))) {
        return None;
    }
    if calls.call_occurrences.iter().any(|site| !scalar_calls.contains(&site.ordinal)
        && !calls.structure.checker_direct_targets.contains_key(&site.ordinal)) { return None; }
    Some((writes || !covered.is_empty() || !prefix_reads.is_empty(), scalar_calls))
}

#[cfg(feature = "internal-checker")]
enum ObservedBoolean<'a> {
    Literal(bool),
    Module(&'a wosy_syntax::SourceSpan),
    Lexical(&'a ReferenceBindingId),
    Not(OccurrenceOrdinal),
    Integer(OccurrenceOrdinal, IntegerRelation, OccurrenceOrdinal),
    Getter,
    FromFloatCall(Vec<OccurrenceOrdinal>),
    ShortCircuit { left: OccurrenceOrdinal, right: OccurrenceOrdinal, when: bool },
}

#[cfg(feature = "internal-checker")]
fn observed_boolean_node(calls: &FunctionCallSites, site: OccurrenceOrdinal) -> Option<ObservedBoolean<'_>> {
    if calls.structure.checked_types.expressions.get(&site)? != &ScalarType::Bool { return None; }
    if let Some(value) = calls.structure.observed_bool_literals.get(&site) {
        return Some(ObservedBoolean::Literal(*value));
    }
    match calls.prepared_plain_name(site) {
        Some(PlainNameIdentity::ModuleValue(declaration)) => return Some(ObservedBoolean::Module(declaration)),
        Some(PlainNameIdentity::Lexical(binding)) => return Some(ObservedBoolean::Lexical(binding)),
        _ => {}
    }
    if let Some(operand) = calls.structure.observed_bool_negations.get(&site) {
        return Some(ObservedBoolean::Not(*operand));
    }
    if let Some((left, operator, right)) = calls.structure.prepared_range_binary.get(&site) {
        let ty = calls.structure.checked_types.expressions.get(left)?;
        if is_integer_type(ty) && calls.structure.checked_types.expressions.get(right)? == ty {
            return Some(ObservedBoolean::Integer(*left, IntegerRelation::from_operator(operator)?, *right));
        }
    }
    if observed_getter_signature(calls, site).is_some() { return Some(ObservedBoolean::Getter); }
    if let Some(args) = observed_float_argument_sites(calls,site,&ScalarType::Bool) { return Some(ObservedBoolean::FromFloatCall(args)); }
    let branch = calls.short_circuits.get(&site)?;
    Some(ObservedBoolean::ShortCircuit { left: branch.left, right: branch.right, when: branch.evaluate_right_when })
}

#[cfg(feature = "internal-checker")]
struct ObservedBooleanInputs<'a> {
    locals: Vec<(&'a ReferenceBindingId, &'a ScalarType)>,
    reads: Vec<(wosy_syntax::SourceSpan, OccurrenceOrdinal, super::reference::ModuleStorageRole)>,
    calls: Vec<OccurrenceOrdinal>,
    integer: bool,
}

#[cfg(feature = "internal-checker")]
fn observed_boolean_inputs(calls: &FunctionCallSites, condition: OccurrenceOrdinal) -> Option<ObservedBooleanInputs<'_>> {
    use super::reference::ModuleStorageRole;
    let mut todo = vec![condition];
    let mut inputs = ObservedBooleanInputs { locals: Vec::new(), reads: Vec::new(), calls: Vec::new(), integer: false };
    while let Some(site) = todo.pop() {
        match observed_boolean_node(calls, site)? {
            ObservedBoolean::Getter => inputs.calls.push(site),
            ObservedBoolean::FromFloatCall(args) => {
                inputs.calls.push(site);
                for argument in args {
                    if let Some(place) = observed_f32_array::expression(calls,argument) {
                        inputs.reads.push((place.declaration.clone(),place.site,ModuleStorageRole::Project));
                    }
                }
            }
            ObservedBoolean::Module(declaration) => inputs.reads.push((declaration.clone(), site, ModuleStorageRole::Read)),
            ObservedBoolean::Not(operand) => todo.push(operand),
            ObservedBoolean::Integer(left, _, right) => {
                inputs.integer = true;
                for operand in [left, right] {
                    observed_integer::sites(calls, operand, |declaration,site,role| {
                        inputs.reads.push((declaration.clone(),site,role));
                    }, |at| inputs.calls.push(at), |binding,ty| inputs.locals.push((binding,ty)))?;
                }
            }
            ObservedBoolean::ShortCircuit { left, right, .. } => { todo.push(right); todo.push(left); }
            ObservedBoolean::Literal(_) => {}
            ObservedBoolean::Lexical(binding) => inputs.locals.push((binding, &ScalarType::Bool))
        }
    }
    Some(inputs)
}

#[cfg(feature = "internal-checker")]
fn observed_locals_are_singletons(roots: &IntegerRoots<'_>, path: &IntegerInputs,
    locals: &[(&ReferenceBindingId, &ScalarType)]) -> bool {
    locals.iter().all(|(binding, ty)| {
        let Some((axis, actual)) = roots.lookup(binding) else { return false; };
        actual == *ty && path.0.iter().all(|row| row.get(axis).and_then(|cell| cell.singleton_value()).is_some())
    })
}

#[cfg(all(test, feature = "internal-checker"))]
pub(super) fn assert_observed_guard_partition(calls: &FunctionCallSites) {
    let boundary = &calls.boundary;
    let [parameter] = boundary.parameters.as_slice() else { panic!("one integer input"); };
    let [binding] = boundary.checker_parameter_bindings.as_deref().unwrap()
        else { panic!("one checked input identity"); };
    let mut evaluations = calls.structure.blocks[calls.structure.root.0].items.iter().map(|item| {
        let BlockItemKind::Evaluation { expression } = item.kind else { panic!("expected conditional"); };
        match calls.conditionals.get(&expression).unwrap() {
            ConditionalRegion::Unit { condition, .. } | ConditionalRegion::Value { condition, .. } => *condition,
        }
    });
    let pure = evaluations.next().unwrap();
    let with_storage = evaluations.next().unwrap();
    assert!(evaluations.next().is_none());
    let work = std::cell::Cell::new(0);
    let history = std::cell::RefCell::new(CallableHistories {
        shared: true, work: &work, nodes: Vec::new(), interned: HashMap::new(),
        outgoing_call: None, scalar_return_steps: None, unit_return_arity: None,
        unit_return_paths: None, received_unit_paths: None, step_owner: None, stopped: false,
    });
    let mut roots = IntegerRoots {
        callable_history: Some(&history),
        observed_float_field_read: Some(&|_,_| None),
        ..IntegerRoots::default()
    };
    roots.add(binding, &parameter.ty);
    let storage = Rc::new(ProjectedStorage::default());
    let path = |input| {
        let mut row = IntegerRow::new(vec![Rc::new(input)]);
        row.storage = Some(Rc::clone(&storage));
        IntegerInputs(vec![row])
    };
    let interval = path(IntegerSet::from_type(&parameter.ty).unwrap());
    assert!(matches!(interval.observed_boolean_guard(calls, pure, &roots), Some(None)));
    assert_eq!(work.get(), 0);
    let [no, yes] = interval.callable_compound_branch(calls, pure, &roots, [true,true]).unwrap().unwrap();
    for value in 0..=15i128 {
        assert_eq!(yes.includes_signed(&[value]), (7..11).contains(&value));
        assert_eq!(no.includes_signed(&[value]), !(7..11).contains(&value));
    }
    let exact = path(IntegerSet::singleton(&8.into()));
    assert!(matches!(exact.observed_boolean_guard(calls, pure, &roots), Some(Some(_))));
    // The same exact local does not authorize guessing the unavailable source slot.
    assert!(exact.observed_boolean_guard(calls, with_storage, &roots).is_none());
}

#[cfg(feature = "internal-checker")]
fn evaluate_observed_boolean(calls: &FunctionCallSites, condition: OccurrenceOrdinal,
    roots: &IntegerRoots<'_>, row: &mut IntegerRow) -> Option<bool> {
    use super::checker_project::ObservedExactValue;
    let mut pending = Vec::new();
    let mut site = condition;
    let history = roots.callable_history?;
    enum Resume { Not, Branch { right: OccurrenceOrdinal, when: bool } }
    'evaluate: loop {
        history.borrow().charge(1)?;
        let mut value = match observed_boolean_node(calls, site)? {
            ObservedBoolean::Literal(value) => value,
            ObservedBoolean::Module(declaration) => {
                let ObservedExactValue::Boolean(value) = row.storage.as_ref()?.observed_atom(declaration)? else { return None; };
                value
            }
            ObservedBoolean::Lexical(binding) => {
                let (axis, ty) = roots.lookup(binding)?;
                if ty != &ScalarType::Bool { return None; }
                bool_result_lane(row.get(axis)?.singleton_value()?)? == 1
            }
            ObservedBoolean::Getter => {
                let ObservedExactValue::Boolean(value) = evaluate_observed_getter(calls,site,roots,row)?
                    else { return None; };
                value
            }
            ObservedBoolean::FromFloatCall(args) => {
                let ObservedExactValue::Boolean(value)=evaluate_observed_scalar_from_f32(calls,site,&args,roots,row)?
                    else { return None; };
                value
            }
            ObservedBoolean::Integer(left, relation, right) => {
                let left = observed_integer::evaluate(calls, left, roots, row)?;
                let right = observed_integer::evaluate(calls, right, roots, row)?;
                relation.accepts(left.cmp(&right))
            }
            ObservedBoolean::Not(operand) => { pending.push(Resume::Not); site = operand; continue; }
            ObservedBoolean::ShortCircuit { left, right, when } => {
                pending.push(Resume::Branch { right, when }); site = left; continue;
            }
        };
        // Outer condition is already recorded by the block cursor. Keep
        // only actually evaluated child atoms, in evaluation order.
        if site != condition {
            let at = calls.occurrences.get(site.0)?.span;
            let mut history = history.borrow_mut();
            let step = history.step_owner.map_or(CallableHistoryStep::Branch(at,value),
                |owner| CallableHistoryStep::ProviderBranch(owner,at,value));
            history.append(row, step);
        }
        while let Some(continuation) = pending.pop() {
            match continuation {
                Resume::Not => value = !value,
                Resume::Branch { right, when } if value == when => { site = right; continue 'evaluate; }
                Resume::Branch { .. } => {}
            }
        }
        return Some(value);
    }
}

#[cfg(feature = "internal-checker")]
fn observed_local_float_write(calls: &FunctionCallSites, position: BlockPosition) -> Option<(&ReferenceBindingId, OccurrenceOrdinal)> {
    let (binding, ty, rhs, destination) = checked_scalar_assignment(calls, position)?;
    if ty != &ScalarType::F32 || calls.structure.checked_types.expressions.get(&rhs)? != ty
        || calls.structure.checked_types.places.get(&destination)? != ty
        || binding.kind != super::ReferenceBindingKind::Declared
    { return None; }
    Some((binding, rhs))
}

#[cfg(feature = "internal-checker")]
struct ObservedFloatChoice<'a> {
    condition: OccurrenceOrdinal,
    left: OccurrenceOrdinal,
    right: OccurrenceOrdinal,
    operator: &'a BinaryOperator,
    yes: OccurrenceOrdinal,
    no: OccurrenceOrdinal,
}

#[cfg(feature = "internal-checker")]
fn observed_float_choice(calls: &FunctionCallSites, at: OccurrenceOrdinal) -> Option<ObservedFloatChoice<'_>> {
    let structure = &calls.structure;
    if structure.checked_types.expressions.get(&at)? != &ScalarType::F32 { return None; }
    let ConditionalRegion::Value { condition, then_block, else_block, resume, .. } = calls.conditionals.get(&at)? else { return None; };
    if *resume != at { return None; }
    let (left, operator, right) = structure.projected_f32_comparisons.get(condition)?;
    let result = |block: BlockOrdinal| {
        let [item] = structure.blocks.get(block.0)?.items.as_slice() else { return None; };
        let BlockItemKind::FinalOutput(slot) = item.kind else { return None; };
        (slot.output == 0 && structure.checked_types.expressions.get(&slot.expression) == Some(&ScalarType::F32)).then_some(slot.expression)
    };
    Some(ObservedFloatChoice { condition: *condition, left: *left, right: *right, operator,
        yes: result(*then_block)?, no: result(*else_block)? })
}

#[cfg(feature = "internal-checker")]
pub(super) type ObservedScalarGetter<'a> = dyn Fn(&FunctionCallSites, OccurrenceOrdinal, &ProjectedStorage)
    -> Option<super::checker_project::ObservedExactValue> + 'a;

#[cfg(feature = "internal-checker")]
pub(super) fn observed_getter_signature(calls: &FunctionCallSites, site: OccurrenceOrdinal) -> Option<&CheckedCallSignature> {
    if !calls.structure.checker_direct_targets.contains_key(&site) { return None; }
    let signature = calls.checked_call_signatures.get(&site)?;
    let [out] = signature.outputs.outputs.as_slice() else { return None; };
    (signature.parameters.is_empty() && (out.ty == ScalarType::Bool || is_integer_type(&out.ty))
        && calls.structure.checked_types.expressions.get(&site) == Some(&out.ty)).then_some(signature)
}

#[cfg(feature = "internal-checker")]
fn evaluate_observed_getter(calls: &FunctionCallSites, site: OccurrenceOrdinal, roots: &IntegerRoots<'_>,
    row: &mut IntegerRow) -> Option<super::checker_project::ObservedExactValue> {
    let mut history = roots.callable_history?.borrow_mut();
    history.charge(2)?;
    let value = roots.observed_scalar_getter?(calls,site,row.storage.as_ref()?)?;
    let span = calls.occurrences.get(site.0)?.span;
    let call = history.boundary(span,false);
    let returned = history.boundary(span,true);
    history.append(row,call);
    history.append(row,returned);
    Some(value)
}

#[cfg(feature = "internal-checker")]
pub(super) type ObservedProviderCall<'a> = dyn Fn(&FunctionCallSites, OccurrenceOrdinal,
    Vec<super::checker_project::ObservedExactValue>, &mut ProjectedStorage,
    Option<&dyn Fn() -> Option<Vec<CallableHistoryStep>>>)
    -> Option<(Option<super::checker_project::ObservedExactValue>, Option<usize>, usize)> + 'a;

#[cfg(feature = "internal-checker")]
fn observed_mixed_provider_arguments(calls:&FunctionCallSites,at:OccurrenceOrdinal) -> Option<Vec<(OccurrenceOrdinal,&ScalarType)>> {
    let signature=calls.checked_call_signatures.get(&at)?;
    let mixed = signature.parameters.contains(&ScalarType::I32) && signature.parameters.contains(&ScalarType::F32)
        && signature.parameters.iter().all(|ty| matches!(ty,ScalarType::I32|ScalarType::F32));
    // Unary and binary ordinary integer calls keep their existing
    // partitioned solver. The observed provider handles exact wide calls.
    let wide = signature.parameters.len()>2 && signature.parameters.iter().all(|ty| *ty==ScalarType::I32);
    if !calls.structure.checker_direct_targets.contains_key(&at) || !(mixed||wide)
        || !matches!(signature.outputs.outputs.as_slice(),[out] if out.ty==ScalarType::I32)
    { return None; }
    signature.parameters.iter().enumerate().map(|(slot,ty)| {
        let OccurrenceNode::Expression(arg)=calls.structure.edges.get(&(
            OccurrenceParent::Expression(at),OccurrenceEdge::CallArgument(slot)))? else { return None; };
        (calls.structure.checked_types.expressions.get(arg)?==ty).then_some((*arg,ty))
    }).collect()
}

#[cfg(feature = "internal-checker")]
fn evaluate_observed_provider(calls:&FunctionCallSites,at:OccurrenceOrdinal,
    args:&[(OccurrenceOrdinal,&ScalarType)],roots:&IntegerRoots<'_>,row:&mut IntegerRow) -> Option<BigInt> {
    use super::checker_project::ObservedExactValue;
    let tracker=roots.callable_history?;
    tracker.borrow().charge(args.len())?;
    let mut values=Vec::with_capacity(args.len());
    for &(site,ty) in args {
        values.push(match ty {
            ScalarType::I32=>ObservedExactValue::Integer(ScalarType::I32,observed_integer::evaluate_pure_argument(calls,site,roots,row)?),
            ScalarType::F32=>ObservedExactValue::F32(if let Some(place)=observed_f32_array::expression(calls,site) {
                observed_f32_array::read(calls,place,roots,row)?
            } else { exact_observed_float_operand(calls,site,row)? }),
            _=>return None,
        });
    }
    let (Some(ObservedExactValue::Integer(ScalarType::I32,value)),trace,work)=
        roots.observed_provider_call?(calls,at,values,Rc::make_mut(row.storage.as_mut()?),None)? else { return None; };
    append_observed_scalar_call(calls,at,roots,row,trace,work)?;
    Some(value)
}

#[cfg(feature = "internal-checker")]
pub(super) type ObservedFloatCall<'a> = dyn Fn(&FunctionCallSites, OccurrenceOrdinal, Vec<projected_f32::ExactF32>)
    -> Option<(super::checker_project::ObservedExactValue, Option<usize>, usize)> + 'a;

#[cfg(feature = "internal-checker")]
fn observed_float_argument_sites(calls: &FunctionCallSites, at: OccurrenceOrdinal, result: &ScalarType) -> Option<Vec<OccurrenceOrdinal>> {
    let signature = calls.checked_call_signatures.get(&at)?;
    if !calls.structure.checker_direct_targets.contains_key(&at) || signature.parameters.is_empty()
        || !signature.parameters.iter().all(|ty| *ty == ScalarType::F32)
        || !matches!(signature.outputs.outputs.as_slice(),[out] if &out.ty == result) { return None; }
    signature.parameters.iter().enumerate().map(|(slot,ty)| {
        let OccurrenceNode::Expression(arg) = calls.structure.edges.get(&(
            OccurrenceParent::Expression(at),OccurrenceEdge::CallArgument(slot)))? else { return None; };
        (calls.structure.checked_types.expressions.get(arg)? == ty).then_some(*arg)
    }).collect()
}

#[cfg(feature = "internal-checker")]
fn evaluate_observed_scalar_from_f32(calls: &FunctionCallSites, at: OccurrenceOrdinal,
    args: &[OccurrenceOrdinal], roots: &IntegerRoots<'_>, row: &mut IntegerRow
) -> Option<super::checker_project::ObservedExactValue> {
    let tracker = roots.callable_history?;
    tracker.borrow().charge(args.len())?;
    let mut values = Vec::with_capacity(args.len());
    for &arg in args {
        values.push(if let Some(place) = observed_f32_array::expression(calls,arg) {
            observed_f32_array::read(calls,place,roots,row)?
        } else { exact_observed_float_operand(calls,arg,row)? });
    }
    apply_observed_float_call(calls,at,roots,row,values)
}

#[cfg(feature = "internal-checker")]
fn apply_observed_float_call(calls: &FunctionCallSites, at: OccurrenceOrdinal, roots: &IntegerRoots<'_>,
    row: &mut IntegerRow, args: Vec<projected_f32::ExactF32>) -> Option<super::checker_project::ObservedExactValue> {
    let (value,trace,work) = roots.observed_float_call?(calls,at,args)?;
    append_observed_scalar_call(calls,at,roots,row,trace,work)?;
    Some(value)
}

#[cfg(feature = "internal-checker")]
fn append_observed_scalar_call(calls:&FunctionCallSites,at:OccurrenceOrdinal,roots:&IntegerRoots<'_>,
    row:&mut IntegerRow,trace:Option<usize>,work:usize) -> Option<()> {
    let span = calls.occurrences.get(at.0)?.span;
    let mut tracker = roots.callable_history?.borrow_mut();
    tracker.charge(work.saturating_add(2))?;
    let enter=tracker.boundary(span,false);
    tracker.append(row,enter);
    if let Some(trace) = trace { tracker.append(row,CallableHistoryStep::ObservedFloatTrace(trace)); }
    let leave=tracker.boundary(span,true);
    tracker.append(row,leave);
    Some(())
}

#[cfg(feature = "internal-checker")]
fn observed_float_expr_sites<'a>(calls: &'a FunctionCallSites, at: OccurrenceOrdinal,
    mut read: impl FnMut(&'a wosy_syntax::SourceSpan, OccurrenceOrdinal, super::reference::ModuleStorageRole), mut call: impl FnMut(OccurrenceOrdinal)) -> Option<()> {
    use super::reference::ModuleStorageRole;
    let mut agenda = vec![at];
    while let Some(at) = agenda.pop() {
        let structure = &calls.structure;
        if structure.checked_types.expressions.get(&at)? != &ScalarType::F32 { return None; }
        if structure.projected_f32_literals.contains_key(&at) || matches!(calls.prepared_plain_name(at), Some(PlainNameIdentity::Lexical(_))) { continue; }
        if let Some(PlainNameIdentity::ModuleValue(declaration)) = calls.prepared_plain_name(at) {
            read(declaration,at,ModuleStorageRole::Read);
            continue;
        }
        if let Some(place) = observed_f32_array::expression(calls,at) {
            read(place.declaration,place.site,ModuleStorageRole::Project);
            continue;
        }
        if let Some(place) = observed_float_read_expr(calls, at) {
            read(place.declaration,place.site,ModuleStorageRole::Project);
            continue;
        }
        if let Some((left, _, right)) = structure.projected_f32_math.get(&at) {
            agenda.push(*right);
            agenda.push(*left);
            continue;
        }
        if let Some(choice) = observed_float_choice(calls, at) {
            agenda.extend([choice.no, choice.yes, choice.right, choice.left]);
            continue;
        }
        let args = observed_float_call_args(calls, at)?;
        call(at);
        agenda.extend(args.into_iter().rev());
    }
    Some(())
}

#[cfg(feature = "internal-checker")]
fn observed_float_read_expr(calls: &FunctionCallSites, at: OccurrenceOrdinal) -> Option<ObservedFloatPlace<'_>> {
    if calls.structure.checked_types.expressions.get(&at)? != &ScalarType::F32 { return None; }
    if let Some((declaration, field)) = calls.prepared_module_direct_member(at) {
        return Some(ObservedFloatPlace { declaration, site: at, field, index: None });
    }
    let OccurrenceNode::Place(place) = calls.structure.edges.get(&(OccurrenceParent::Expression(at), OccurrenceEdge::ExpressionPlace))? else { return None; };
    observed_float_place(calls, *place)
}

#[cfg(feature = "internal-checker")]
fn observed_float_call_args(calls: &FunctionCallSites, at: OccurrenceOrdinal) -> Option<Vec<OccurrenceOrdinal>> {
    let signature = calls.checked_call_signatures.get(&at)?;
    if !calls.structure.checker_direct_targets.contains_key(&at) || !signature.parameters.iter().all(|ty| *ty == ScalarType::F32)
        || !matches!(signature.outputs.outputs.as_slice(), [out] if out.ty == ScalarType::F32) { return None; }
    signature.parameters.iter().enumerate().map(|(slot, ty)| {
        let OccurrenceNode::Expression(arg) = calls.structure.edges.get(&(OccurrenceParent::Expression(at), OccurrenceEdge::CallArgument(slot)))? else { return None; };
        (calls.structure.checked_types.expressions.get(arg)? == ty).then_some(*arg)
    }).collect()
}

#[cfg(feature = "internal-checker")]
fn evaluate_current_float(calls: &FunctionCallSites, at: OccurrenceOrdinal, roots: &IntegerRoots<'_>, row: &mut IntegerRow)
    -> Option<projected_f32::ExactF32>
{
    use projected_f32::ExactF32;
    enum Work<'a> {
        Eval(OccurrenceOrdinal), Binary(&'a BinaryOperator), Call(OccurrenceOrdinal, usize), Branch(ObservedFloatChoice<'a>),
    }
    let tracker = roots.callable_history?;
    let mut pending = vec![Work::Eval(at)];
    let mut values = Vec::<ExactF32>::new();
    while let Some(work) = pending.pop() {
        tracker.borrow().charge(1)?;
        match work {
            Work::Eval(at) => {
                if let Some(value) = exact_observed_float_operand(calls, at, row) { values.push(value); continue; }
                if let Some(PlainNameIdentity::ModuleValue(declaration)) = calls.prepared_plain_name(at) {
                    let super::checker_project::ObservedExactValue::F32(value) = row.storage.as_ref()?.observed_atom(declaration)?
                        else { return None; };
                    values.push(value);
                    continue;
                }
                if let Some(place) = observed_f32_array::expression(calls,at) {
                    values.push(observed_f32_array::read(calls,place,roots,row)?);
                    continue;
                }
                if let Some(place) = observed_float_read_expr(calls, at) {
                    values.push(roots.observed_float_field_read?(row.storage.as_ref()?, &place.cell(roots,row)?)?);
                    continue;
                }
                if let Some((left,op,right)) = calls.structure.projected_f32_math.get(&at) {
                    pending.push(Work::Binary(op));
                    pending.push(Work::Eval(*right));
                    pending.push(Work::Eval(*left));
                    continue;
                }
                if let Some(choice) = observed_float_choice(calls, at) {
                    let (left, right) = (choice.left, choice.right);
                    pending.extend([Work::Branch(choice), Work::Eval(right), Work::Eval(left)]);
                    continue;
                }
                let args = observed_float_call_args(calls, at)?;
                tracker.borrow().charge(args.len())?;
                pending.push(Work::Call(at, args.len()));
                pending.extend(args.into_iter().rev().map(Work::Eval));
            }
            Work::Binary(op) => {
                let right = values.pop()?;
                let left = values.pop()?;
                values.push(left.binary(op, right)?);
            }
            Work::Branch(choice) => {
                let right = f32::from_bits(values.pop()?.0);
                let left = f32::from_bits(values.pop()?.0);
                let selected = IntegerRelation::from_operator(choice.operator)?.accepts(left.partial_cmp(&right)?);
                let span = calls.occurrences.get(choice.condition.0)?.span;
                let mut tracker = tracker.borrow_mut();
                let step = tracker.step_owner.map_or(CallableHistoryStep::Branch(span,selected),
                    |owner| CallableHistoryStep::ProviderBranch(owner,span,selected));
                tracker.append(row, step);
                pending.push(Work::Eval(if selected { choice.yes } else { choice.no }));
            }
            Work::Call(at, arity) => {
                let args = values.split_off(values.len().checked_sub(arity)?);
                let super::checker_project::ObservedExactValue::F32(value) = apply_observed_float_call(calls,at,roots,row,args)?
                    else { return None; };
                values.push(value);
            }
        }
    }
    let [value] = values.as_slice() else { return None; };
    Some(*value)
}

#[cfg(feature = "internal-checker")]
struct ObservedFloatPlace<'a> {
    declaration: &'a wosy_syntax::SourceSpan,
    site: OccurrenceOrdinal,
    field: &'a super::ScalarStructFieldId,
    index: Option<(u64, ObservedFloatIndex<'a>)>,
}

#[cfg(feature = "internal-checker")]
enum ObservedFloatIndex<'a> { Literal(u64), Lexical(&'a ReferenceBindingId) }

#[cfg(feature = "internal-checker")]
impl ObservedFloatPlace<'_> {
    fn cell(&self, roots: &IntegerRoots<'_>, row: &IntegerRow) -> Option<FloatFieldCell> {
        let index = match &self.index {
            None => None,
            Some((length, selector)) => {
                let cell = match selector {
                    ObservedFloatIndex::Literal(value) => *value,
                    ObservedFloatIndex::Lexical(binding) => {
                        let (axis, ty) = roots.lookup(binding)?;
                        if *ty != ScalarType::U64 { return None; }
                        u64::try_from(row.get(axis)?.singleton_value()?).ok()?
                    }
                };
                if cell >= *length { return None; }
                Some(cell)
            }
        };
        Some(FloatFieldCell { declaration: self.declaration.clone(), indices: index.into(),
            structure: self.field.structure.clone(), field: self.field.index })
    }
}

#[cfg(feature = "internal-checker")]
fn observed_float_place(calls: &FunctionCallSites, field_site: OccurrenceOrdinal) -> Option<ObservedFloatPlace<'_>> {
    use super::reference::NamedPlaceRootIdentity;
    let structure = &calls.structure;
    if structure.checked_types.places.get(&field_site)? != &ScalarType::F32 { return None; }
    let field = structure.projected_place_fields.get(&field_site)?;
    let place_base = |site| match structure.edges.get(&(OccurrenceParent::Place(site), OccurrenceEdge::PlaceBase))? {
        OccurrenceNode::Place(base) => Some(*base),
        _ => None,
    };
    let base = place_base(field_site)?;
    if structure.checked_types.places.get(&base)? != &ScalarType::Struct(field.structure.clone()) { return None; }
    if let Some(NamedPlaceRootIdentity::ModuleValue(declaration)) = calls.prepared_named_place_root(base) {
        return Some(ObservedFloatPlace { declaration, site: base, field, index: None });
    }
    let array = place_base(base)?;
    let Some(NamedPlaceRootIdentity::ModuleValue(declaration)) = calls.prepared_named_place_root(array) else { return None; };
    let ScalarType::Array { element, length, .. } = structure.checked_types.places.get(&array)? else { return None; };
    if element.as_ref() != &ScalarType::Struct(field.structure.clone()) { return None; }
    let OccurrenceNode::Expression(index) = structure.edges.get(&(OccurrenceParent::Place(base), OccurrenceEdge::PlaceIndex))? else { return None; };
    if structure.checked_types.expressions.get(index)? != &ScalarType::U64 { return None; }
    let selector = if let Some(literal) = structure.checker_integer_literals.get(index) {
        let literal = u64::try_from(literal).ok()?;
        if literal >= *length { return None; }
        ObservedFloatIndex::Literal(literal)
    } else {
        let PlainNameIdentity::Lexical(binding) = calls.prepared_plain_name(*index)? else { return None; };
        ObservedFloatIndex::Lexical(binding)
    };
    Some(ObservedFloatPlace { declaration, site: array, field, index: Some((*length, selector)) })
}

#[cfg(feature = "internal-checker")]
struct ObservedFloatStructWrite<'a> {
    declaration: &'a wosy_syntax::SourceSpan,
    place: OccurrenceOrdinal,
    structure: &'a super::ScalarStructId,
    fields: Vec<(&'a super::ScalarStructFieldId, OccurrenceOrdinal)>,
}

#[cfg(feature = "internal-checker")]
fn observed_float_struct_write(calls: &FunctionCallSites, position: BlockPosition) -> Option<ObservedFloatStructWrite<'_>> {
    let group = calls.assignments.get(&(position.block, position.item))?;
    let [rhs] = group.rhs_evaluations().as_slice() else { return None; };
    let [destination] = group.destinations().as_slice() else { return None; };
    if group.projected_outputs().len() != 0 { return None; }
    let AssignmentReplacement::Resolved(ScalarType::Struct(structure)) = &destination.replacement else { return None; };
    let DirectDestinationIdentity::Module(declaration) = calls.prepared_direct_destination(destination.destination)? else { return None; };
    if calls.structure.checked_types.expressions.get(&rhs.expression)? != &ScalarType::Struct(structure.clone()) { return None; }
    let count = *calls.structure.projected_struct_literals.get(&rhs.expression)?;
    let mut seen = HashSet::new();
    let mut fields = Vec::with_capacity(count);
    for position in 0..count {
        let OccurrenceNode::Expression(at) = calls.structure.edges.get(&(
            OccurrenceParent::Expression(rhs.expression), OccurrenceEdge::AggregateField(position),
        ))? else { return None; };
        let field = calls.structure.literal_fields.get(at)?;
        if &field.structure != structure || !seen.insert(field.index) || calls.structure.checked_types.expressions.get(at)? != &ScalarType::F32 { return None; }
        fields.push((field, *at));
    }
    if fields.is_empty() || !(0..fields.len()).all(|index| seen.contains(&index)) { return None; }
    Some(ObservedFloatStructWrite { declaration, place: destination.destination, structure, fields })
}

#[cfg(feature = "internal-checker")]
enum ObservedFloatRhs<'a> { Literal(projected_f32::ExactF32), Field(ObservedFloatPlace<'a>), Expression(OccurrenceOrdinal) }

#[cfg(feature = "internal-checker")]
fn observed_float_write(calls: &FunctionCallSites, position: BlockPosition) -> Option<(ObservedFloatPlace<'_>, ObservedFloatRhs<'_>)> {
    let group = calls.assignments.get(&(position.block, position.item))?;
    let [rhs] = group.rhs_evaluations().as_slice() else { return None; };
    let [destination] = group.destinations().as_slice() else { return None; };
    if group.projected_outputs().len() != 0 || !matches!(destination.replacement, AssignmentReplacement::Resolved(ScalarType::F32)) { return None; }
    let target = observed_float_place(calls, destination.destination)?;
    if calls.structure.checked_types.expressions.get(&rhs.expression)? != &ScalarType::F32 { return None; }
    let value = if let Some(bits) = calls.structure.projected_f32_literals.get(&rhs.expression) {
        ObservedFloatRhs::Literal(projected_f32::ExactF32::checked_bits(*bits)?)
    } else if let Some((declaration, field)) = calls.prepared_module_direct_member(rhs.expression) {
        ObservedFloatRhs::Field(ObservedFloatPlace { declaration, site: rhs.expression, field, index: None })
    } else if let Some(place) = observed_float_read_expr(calls, rhs.expression) {
        ObservedFloatRhs::Field(place)
    } else { ObservedFloatRhs::Expression(rhs.expression) };
    Some((target, value))
}

#[cfg(feature = "internal-checker")]
struct ProjectedIntegerStoragePlace<'a> {
    site: OccurrenceOrdinal,
    declaration: &'a wosy_syntax::SourceSpan,
    index: Option<usize>,
    ty: &'a ScalarType,
}

#[cfg(feature = "internal-checker")]
impl ProjectedIntegerStoragePlace<'_> {
    fn read<'s>(&self, storage: &'s ProjectedStorage) -> Option<&'s Rc<IntegerSet>> {
        let initialized = match self.index {
            Some(index) => {
                let (ScalarType::Array { element, .. }, cells) = storage.fixed_arrays.get(self.declaration)? else { return None; };
                if element.as_ref() != self.ty { return None; }
                cells.get(index)
            }
            None => {
                let (observed, cell) = storage.scalars.get(self.declaration)?;
                (observed == self.ty).then_some(cell)
            }
        }?;
        Some(storage.changes.get(&(self.declaration.clone(), self.index)).unwrap_or(initialized))
    }
}

#[cfg(feature = "internal-checker")]
fn projected_integer_storage_read<'a>(calls: &'a FunctionCallSites, expression: OccurrenceOrdinal, ty: &'a ScalarType) -> Option<ProjectedIntegerStoragePlace<'a>> {
    if calls.structure.checked_types.expressions.get(&expression)? != ty { return None; }
    if let Some(PlainNameIdentity::ModuleValue(declaration)) = calls.prepared_plain_name(expression) {
        return Some(ProjectedIntegerStoragePlace { site: expression, declaration, index: None, ty });
    }
    let Some(OccurrenceNode::Place(place)) = calls.structure.edges.get(&(
        OccurrenceParent::Expression(expression), OccurrenceEdge::ExpressionPlace,
    )) else { return None; };
    projected_integer_storage_index(calls, *place, ty)
}

#[cfg(feature = "internal-checker")]
fn projected_integer_storage_index<'a>(calls: &'a FunctionCallSites, site: OccurrenceOrdinal, ty: &'a ScalarType) -> Option<ProjectedIntegerStoragePlace<'a>> {
    use super::reference::NamedPlaceRootIdentity;
    let parent = OccurrenceParent::Place(site);
    let Some(OccurrenceNode::Place(base)) = calls.structure.edges.get(&(parent, OccurrenceEdge::PlaceBase)) else { return None; };
    let Some(OccurrenceNode::Expression(index)) = calls.structure.edges.get(&(parent, OccurrenceEdge::PlaceIndex)) else { return None; };
    let Some(NamedPlaceRootIdentity::ModuleValue(declaration)) = calls.prepared_named_place_root(*base) else { return None; };
    let Some(ScalarType::Array { element, .. }) = calls.structure.checked_types.places.get(base) else { return None; };
    if element.as_ref() != ty { return None; }
    if calls.structure.checked_types.places.get(&site)? != ty || calls.structure.checked_types.expressions.get(index)? != &ScalarType::U64 { return None; }
    let index = usize::try_from(calls.structure.checker_integer_literals.get(index)?).ok()?;
    Some(ProjectedIntegerStoragePlace { site: *base, declaration, index: Some(index), ty })
}

#[cfg(feature = "internal-checker")]
struct ProjectedIntegerStorageWrite<'a> {
    declaration: &'a wosy_syntax::SourceSpan,
    index: Option<usize>,
    ty: &'a ScalarType,
    value: Cow<'a, BigInt>,
}

#[cfg(feature = "internal-checker")]
impl ProjectedIntegerStorageWrite<'_> {
    fn apply(&self, storage: &mut ProjectedStorage) -> Option<()> {
        match self.index {
            Some(index) => storage.overwrite_array_element(self.declaration, self.ty, index, &self.value),
            None => storage.overwrite_scalar(self.declaration, self.ty, &self.value),
        }
    }
}

#[cfg(feature = "internal-checker")]
fn projected_integer_storage_write(calls: &FunctionCallSites, position: BlockPosition) -> Option<ProjectedIntegerStorageWrite<'_>> {
    let group = calls.assignments.get(&(position.block, position.item))?;
    let [rhs] = group.rhs_evaluations().as_slice() else { return None; };
    let [destination] = group.destinations().as_slice() else { return None; };
    if group.projected_outputs().len() != 0 { return None; }
    let AssignmentReplacement::Resolved(ty) = &destination.replacement else { return None; };
    let site = destination.destination;
    if ty == &ScalarType::Bool {
        let Some(DirectDestinationIdentity::Module(declaration)) = calls.prepared_direct_destination(site) else { return None; };
        let value = *calls.structure.observed_bool_literals.get(&rhs.expression)?;
        return Some(ProjectedIntegerStorageWrite { declaration, index: None, ty, value: Cow::Owned(BigInt::from(u8::from(value))) });
    }
    let value = calls.structure.checker_integer_literals.get(&rhs.expression)?;
    if !is_integer_type(ty) || !super::typecheck::integer_literal_fits_type(value, ty) { return None; }
    let value = Cow::Borrowed(value);
    if let Some(DirectDestinationIdentity::Module(declaration)) = calls.prepared_direct_destination(site) {
        return Some(ProjectedIntegerStorageWrite { declaration, index: None, ty, value });
    }
    let place = projected_integer_storage_index(calls, site, ty)?;
    Some(ProjectedIntegerStorageWrite { declaration: place.declaration, index: place.index, ty, value })
}

pub(super) fn checked_scalar_assignment(
    calls: &FunctionCallSites, position: BlockPosition,
) -> Option<(&ReferenceBindingId, &ScalarType, OccurrenceOrdinal, OccurrenceOrdinal)> {
    let group = calls.assignments.get(&(position.block, position.item))?;
    let [rhs] = group.rhs_evaluations().as_slice() else { return None; };
    let [destination] = group.destinations().as_slice() else { return None; };
    if group.projected_outputs().len() != 0 {
        return None;
    }
    let DirectDestinationIdentity::Existing(binding) =
        calls.prepared_direct_destination(destination.destination)?
    else { return None; };
    let AssignmentReplacement::Resolved(replacement) = &destination.replacement else { return None; };
    Some((binding, replacement, rhs.expression, destination.destination))
}

#[cfg(feature = "internal-checker")]
pub(super) fn exact_contextual_summary_leaf(calls: &FunctionCallSites) -> bool {
    fn eligible(calls: &FunctionCallSites) -> Option<()> {
        let (formal, ty) = calls.contextual_formal()?;
        let structure = &calls.structure;
        if !matches!(calls.boundary.results.as_slice(), [out] if out.ty == ScalarType::Unit)
            || structure.blocks.len() != 1 || calls.assignments.len() != 1
            || !calls.arms.is_empty() || !calls.call_occurrences.is_empty()
            || !calls.allocation_length_calls.is_empty() || !structure.checker_directives.is_empty()
        {
            return None;
        }
        let [item] = structure.blocks.get(structure.root.0)?.items.as_slice() else { return None; };
        let BlockItemKind::Assignment { group } = item.kind else { return None; };
        let update = structure.checker_contextual_counter_updates.get(&(group.block, group.item))?;
        let (binding, target_type, rhs, destination) = checked_scalar_assignment(calls, group)?;
        let amount_matches = match (calls.boundary.parameters.as_slice(), &update.amount) {
            ([], super::reference::CheckerContextualCounterOperand::Literal(_)) => true,
            ([parameter], super::reference::CheckerContextualCounterOperand::Lexical(binding)) => {
                parameter.ordinal == 0 && &parameter.ty == ty
                    && matches!(calls.boundary.checker_parameter_bindings.as_deref(), Some([formal]) if formal == binding)
                    && !structure.blocks[structure.root.0].unsafe_context
            }
            _ => false,
        };
        (binding == formal && target_type == ty && rhs == update.rhs
            && matches!(update.operator, BinaryOperator::Add | BinaryOperator::Subtract)
            && amount_matches
            && structure.checker_contextual_occurrences.contains(&destination)).then_some(())
    }
    eligible(calls).is_some()
}

#[cfg(feature = "internal-checker")]
pub(super) fn backward_literal_overwrite_failure(
    calls: &FunctionCallSites, failure: &IntegerCheckFailure<'_>,
) -> Option<(ScalarType, BigInt, BigInt, BigInt)> {
    let structure = &calls.structure;
    let [narrow, write, require] = structure.blocks.get(structure.root.0)?.items.as_slice() else { return None; };
    let BlockItemKind::Evaluation { expression: narrow_expression } = narrow.kind else { return None; };
    let BlockItemKind::Assignment { group } = write.kind else { return None; };
    let BlockItemKind::Evaluation { expression: require_expression } = require.kind else { return None; };
    if require_expression != failure.directive {
        return None;
    }
    let narrow = structure.checker_directives.get(&narrow_expression)?;
    let require = structure.checker_directives.get(&require_expression)?;
    if narrow.operation != CheckerOperation::Narrow || require.operation != CheckerOperation::Require {
        return None;
    }
    let CheckerPredicate::Integer(entry_check) = narrow.predicate.as_ref()? else { return None; };
    let CheckerPredicate::Integer(failure_check) = require.predicate.as_ref()? else { return None; };
    if entry_check.binding != failure_check.binding {
        return None;
    }
    let [parameter] = calls.boundary.parameters.as_slice() else { return None; };
    let [formal] = calls.boundary.checker_parameter_bindings.as_deref()? else { return None; };
    let [(failure_axis, failure_type)] = failure.axes.as_slice() else { return None; };
    if *failure_axis != formal || *failure_type != &parameter.ty {
        return None;
    }
    let (destination, replacement, value) = checked_literal_assignment(calls, group)?;
    let [row] = failure.state.0.as_slice() else { return None; };
    let [current] = row.as_slice() else { return None; };
    if destination != formal || &entry_check.binding != formal
        || replacement != &parameter.ty || entry_check.ty != parameter.ty || failure_check.ty != parameter.ty
        || entry_check.operator != BinaryOperator::Less || failure_check.operator != BinaryOperator::Less
        || value < &failure_check.bound || current.singleton_value()? != value
    {
        return None;
    }
    let (lower, mut upper) = super::typecheck::integer_bounds(&parameter.ty)?;
    if entry_check.bound <= lower {
        return None;
    }
    if entry_check.bound <= upper {
        upper = &entry_check.bound - 1u8;
    }
    Some((parameter.ty.clone(), lower, upper, value.clone()))
}

pub(super) fn integer_local<'a>(
    calls: &'a FunctionCallSites,
    region: &'a BindingRegion,
    block: BlockOrdinal,
    item: usize,
) -> Option<(&'a ReferenceBindingId, &'a ScalarType, &'a BigInt)> {
    let identity = calls.structure.checker_integer_locals.get(&(block, item))?;
    let BindingInitialization::Outputs(outputs) = &region.initialization else {
        return None;
    };
    let [receiver] = region.receivers() else {
        return None;
    };
    let value = calls.structure.checker_integer_literals.get(&outputs.primary)?;
    Some((identity, &receiver.ty, value))
}


#[cfg(feature = "internal-checker")]
#[test]
fn nominal_hidden_affine_anchor_reanchors_to_exact_visible_endpoints() {
    let domain = IntegerSet::from_type(&ScalarType::I8).unwrap()
        .keep(&BinaryOperator::GreaterEqual, &1.into()).unwrap()
        .keep(&BinaryOperator::LessEqual, &3.into()).unwrap();
    let mut row = IntegerRow::new(vec![Rc::new(domain)]);
    row.test_append_affine(0, Rc::new(IntegerAffineTransform { reflected: true, offset: 6.into() })).unwrap();
    row.test_append_affine(0, Rc::new(IntegerAffineTransform { reflected: false, offset: 1.into() })).unwrap();
    let mut state = IntegerInputs(vec![row]);
    state.remove_snapshot_axes(&[None, Some(0), Some(1)], &mut Vec::new(), &mut 0).unwrap();
    assert!(state.includes_signed(&[5, 2]));
    assert!(state.includes_signed(&[3, 4]));
    assert!(!state.includes_signed(&[5, 4]));
}

#[cfg(feature = "internal-checker")]
#[test]
fn simultaneous_parallel_rows_keep_old_origins_and_relations() {
    let domain = |lo, hi| Rc::new(IntegerSet::from_type(&ScalarType::I8).unwrap()
        .keep(&BinaryOperator::GreaterEqual, &BigInt::from(lo)).unwrap()
        .keep(&BinaryOperator::LessEqual, &BigInt::from(hi)).unwrap());
    let old_first = domain(1, 3);
    let old_second = domain(7, 9);
    let mut row = IntegerRow::new(vec![old_first.clone(), old_second]);
    row.append_alias(0, old_first);
    row.callable_history = 37;
    row.storage = Some(Rc::new(ProjectedStorage::default()));
    let changes = [
        Some(ParallelScalarSource::Copy(1)),
        Some(ParallelScalarSource::Copy(0)),
        None,
    ];
    let mut work = 0;
    let updated = IntegerInputs(vec![row.clone()]).parallel_overwrite(&changes, &mut work).unwrap();
    assert!(updated.includes_signed(&[8, 2, 2]));
    assert!(!updated.includes_signed(&[2, 8, 2]));
    assert!(!updated.includes_signed(&[8, 2, 3]));
    assert_eq!(updated.0[0].callable_history,37);
    assert_eq!(updated.0[0].storage,row.storage);
    assert_eq!(updated.row_equal_axes(0).unwrap(), [(2, 1)]);
    assert!(work > 0);
    let mut exhausted = FORMER_TRANSFER_CEILING;
    assert_eq!(IntegerInputs(vec![row]).parallel_overwrite(&changes, &mut exhausted), Some(updated));
    assert!(exhausted > FORMER_TRANSFER_CEILING);
}

#[cfg(feature = "internal-checker")]
#[test]
fn bounded_snapshot_index_preserves_holes_and_affine_preimages_before_aliasing() {
    let singleton = |value: i32| Rc::new(IntegerSet::singleton(&BigInt::from(value)));
    let domain = Rc::new(IntegerSet::union([singleton(0).as_ref(), singleton(2).as_ref()]));
    let mut row = IntegerRow::new(vec![domain, singleton(42), singleton(99)]);
    assert!(row.test_append_affine(0, Rc::new(IntegerAffineTransform { reflected: true, offset: 6.into() })).is_some());
    use super::checker_directive::CheckerSnapshotNode as Node;
    let fields = |index| [0, 1, 3].get(index).copied();
    let array = Node::Array(Box::new([Node::Leaf(0), Node::Leaf(1), Node::Leaf(2)]));
    let steps = [(3, SnapshotIndexValue::Axis(0))];
    let mut work = 0;
    let result = IntegerInputs(vec![row.clone()]).bounded_snapshot_path(&array, &steps, fields, &mut work).unwrap();
    assert_eq!(result.row_count(), 2);
    assert!(result.includes_signed(&[0, 42, 99, 6, 0]));
    assert!(result.includes_signed(&[2, 42, 99, 4, 4]));
    assert!(!result.includes_signed(&[0, 42, 99, 6, 4]));
    assert!(!result.includes_signed(&[1, 42, 99, 5, 42]));
    let shorter = Node::Array(Box::new([Node::Leaf(0), Node::Leaf(1)]));
    assert!(IntegerInputs(vec![row.clone()]).bounded_snapshot_path(&shorter,
        &[(2, SnapshotIndexValue::Axis(0))], fields, &mut 0).is_none());
    let mut almost_exhausted = FORMER_TRANSFER_CEILING - 1;
    assert_eq!(IntegerInputs(vec![row]).bounded_snapshot_path(&array, &steps, fields, &mut almost_exhausted), Some(result));
    assert!(almost_exhausted > FORMER_TRANSFER_CEILING);
}

#[test]
fn affine_class_composes_and_refines_from_non_anchor_members() {
    let domain = IntegerSet::from_type(&ScalarType::U8).unwrap()
        .keep(&BinaryOperator::LessEqual, &4.into()).unwrap();
    let reflection = Rc::new(IntegerAffineTransform { reflected: true, offset: 4.into() });
    let mut row = IntegerRow::new(vec![Rc::new(domain)]);
    row.test_append_affine(0, Rc::clone(&reflection)).unwrap();
    row.test_append_affine(1, Rc::new(IntegerAffineTransform { reflected: false, offset: 1.into() })).unwrap();
    row.test_append_affine(1, reflection).unwrap();
    assert_eq!(row.canonical_axis(3), 0);
    let mut rows = IntegerInputs(vec![row]);
    assert!(rows.includes_signed(&[3i128, 1, 2, 3]));
    assert!(!rows.includes_signed(&[3i128, 2, 2, 3]));
    rows.restrict_axis(2, &IntegerSet::singleton(&2.into()));
    for (axis, value) in [3, 1, 2, 3].into_iter().enumerate() {
        assert_eq!(rows.singleton_at(axis), Some(&BigInt::from(value)));
    }
    rows.0[0].truncate(2);
    assert_eq!(rows.0[0].affine_classes().next().unwrap().members.len(), 1);
    rows.0[0].truncate(1);
    assert!(rows.0[0].affine.is_none());
}

#[test]
fn wide_affine_class_allows_identity_alias_and_releases_truncated_members() {
    let members = 128usize;
    let domain = IntegerSet::from_type(&ScalarType::U16).unwrap()
        .keep(&BinaryOperator::LessEqual, &4.into()).unwrap();
    let mut row = IntegerRow::new(vec![Rc::new(domain)]);
    for index in 1..=members {
        row.test_append_affine(0, Rc::new(IntegerAffineTransform { reflected: false, offset: index.into() })).unwrap();
    }
    assert_eq!(row.affine_classes().next().unwrap().members.len(), members);
    let next = Rc::new(IntegerAffineTransform { reflected: false, offset: (members + 1).into() });
    let cancel = Rc::new(IntegerAffineTransform { reflected: false, offset: -BigInt::from(members) });
    row.test_append_affine(members, cancel).unwrap();
    assert_eq!(row.canonical_axis(members + 1), 0);
    row.replace_domain(members, Rc::new(IntegerSet::singleton(&(members + 2).into())));
    assert_eq!(row[0].singleton_value(), Some(&2.into()));
    assert_eq!(row[members + 1].singleton_value(), Some(&2.into()));
    row.truncate(members);
    assert_eq!(row.affine_classes().next().unwrap().members.len(), members - 1);
    assert_eq!(row.test_append_affine(0, next), Some(()));
}

#[cfg(feature = "internal-checker")]
#[test]
fn typed_bool_domain_is_exact_and_only_available_to_ordinary_ingress() {
    assert!(IntegerSet::from_type(&ScalarType::Bool).is_none());
    assert!(ordinary_parameter_set(&ScalarType::Bool, false).is_none());
    let ordinary = ordinary_parameter_set(&ScalarType::Bool, true).unwrap();
    assert_eq!(ordinary.extremes(), Some((&BigInt::from(0u8), &BigInt::from(1u8))));
    assert!(!ordinary.contains(&BigInt::from(2u8)));
}

#[cfg(feature = "internal-checker")]
#[test]
fn independent_layout_splits_exactly_at_signed_and_unsigned_extrema() {
    let relations = [BinaryOperator::Less, BinaryOperator::LessEqual, BinaryOperator::Equal,
        BinaryOperator::NotEqual, BinaryOperator::GreaterEqual, BinaryOperator::Greater];
    for (ty, min, max, small_min, small_max) in [
        (ScalarType::I8, -128, 127, -128, -127), (ScalarType::U8, 0, 255, 254, 255),
    ] {
        let broad = IntegerSet::from_type(&ty).unwrap();
        let small = broad.keep(&BinaryOperator::GreaterEqual, &small_min.into()).unwrap()
            .keep(&BinaryOperator::LessEqual, &small_max.into()).unwrap();
        let paths = IntegerInputs(vec![IntegerRow::new(vec![Rc::new(small), Rc::new(broad)])]);
        for op in &relations {
            let relation = IntegerRelation::from_operator(op).unwrap();
            let mut work = 0;
            let [no, yes] = paths.ordinary_comparison([0, 1], relation, [true, true], &mut work).unwrap();
            for a in small_min..=small_max {
                for b in min..=max {
                    let values = [i128::from(a), i128::from(b)];
                    let expected = relation.accepts(a.cmp(&b));
                    assert_eq!(yes.includes_signed(&values), expected);
                    assert_eq!(no.includes_signed(&values), !expected);
                }
            }
        }
    }
}

#[cfg(feature = "internal-checker")]
#[test]
fn independent_domain_cardinality_short_circuits_at_the_admission_cap() {
    let broad = IntegerSet::from_type(&ScalarType::I128).unwrap();
    let safe = broad.keep(&BinaryOperator::GreaterEqual, &(-8).into()).unwrap()
        .keep(&BinaryOperator::LessEqual, &7.into()).unwrap();
    let oversized = broad.keep(&BinaryOperator::GreaterEqual, &(-8).into()).unwrap()
        .keep(&BinaryOperator::LessEqual, &8.into()).unwrap();
    let mut work = 0;
    assert_eq!(comparison_domain_size(&safe, MAX_INDEPENDENT_COMPARISON_POINTS, &mut work), Some(Some(16)));
    assert_eq!(comparison_domain_size(&oversized, MAX_INDEPENDENT_COMPARISON_POINTS, &mut work), Some(None));
    assert_eq!(comparison_domain_size(&broad, MAX_INDEPENDENT_COMPARISON_POINTS, &mut work), Some(None));
}

#[cfg(feature = "internal-checker")]
#[test]
fn terminal_independent_comparison_skips_provably_empty_prefix_without_a_point_limit() {
    let universe = IntegerSet::from_type(&ScalarType::I128).unwrap();
    let edge = (BigInt::from(1u8) << 80usize) - 2u8;
    let left = universe.keep(&BinaryOperator::GreaterEqual, &0.into()).unwrap()
        .keep(&BinaryOperator::LessEqual, &(&edge + 2u8)).unwrap();
    let right = universe.keep(&BinaryOperator::GreaterEqual, &edge).unwrap();
    let relation = IntegerRelation::from_operator(&BinaryOperator::GreaterEqual).unwrap();
    let row = IntegerRow::new(vec![Rc::new(left), Rc::new(right)]);
    let mut work = 0;
    assert!(IntegerInputs::visit_ordinary_atom::<true>(&row,
        &OrdinaryIntegerAtom::Lexical([0,1], relation), [false, true], &mut work,
        &mut |witness, lane, _| {
            assert_eq!(lane, 1);
            assert_eq!(witness[0].extremes(), Some((&edge, &edge)));
            assert_eq!(witness[1].extremes(), Some((&edge, &edge)));
            Some(true)
        }).unwrap());
    assert!(work < 128, "actual visit work should not depend on the empty numeric prefix: {work}");
}

#[cfg(feature = "internal-checker")]
#[test]
fn terminal_comparison_pruning_keeps_all_and_only_actual_bindings() {
    let universe = IntegerSet::from_type(&ScalarType::I8).unwrap();
    let left = universe.keep(&BinaryOperator::GreaterEqual, &(-3).into()).unwrap()
        .keep(&BinaryOperator::LessEqual, &2.into()).unwrap()
        .keep(&BinaryOperator::NotEqual, &(-1).into()).unwrap();
    let right = universe.keep(&BinaryOperator::GreaterEqual, &(-1).into()).unwrap()
        .keep(&BinaryOperator::LessEqual, &3.into()).unwrap()
        .keep(&BinaryOperator::NotEqual, &0.into()).unwrap();
    let input = IntegerRow::new(vec![Rc::new(left.clone()), Rc::new(right.clone())]);
    for operator in [BinaryOperator::Less, BinaryOperator::LessEqual, BinaryOperator::Equal,
        BinaryOperator::NotEqual, BinaryOperator::GreaterEqual, BinaryOperator::Greater] {
        let relation = IntegerRelation::from_operator(&operator).unwrap();
        for truth in [false, true] {
            let mut work = 0;
            let mut rows = IntegerInputs::default();
            assert!(!IntegerInputs::visit_ordinary_atom::<true>(&input,
                &OrdinaryIntegerAtom::Lexical([0,1], relation), [!truth, truth], &mut work,
                &mut |row, lane, _| { assert_eq!(lane, usize::from(truth)); rows.0.push(row.into_owned()); Some(false) }).unwrap());
            for l in -4i128..=4 {
                for r in -4i128..=4 {
                    let expected = left.contains(&l.into()) && right.contains(&r.into())
                        && relation.accepts(l.cmp(&r)) == truth;
                    assert_eq!(rows.includes_signed(&[l,r]), expected);
                }
            }
        }
    }
}

#[cfg(feature = "internal-checker")]
#[test]
fn direct_guard_receipts_restrict_existing_bool_axes_without_a_temp_cell() {
    let broad = Rc::new(IntegerSet::ordinary_bool_domain());
    let mut row = IntegerRow::new(vec![Rc::clone(&broad)]);
    row.append_alias(0, broad);
    let mut output = ScalarOutputRows::Guard { lanes: [IntegerInputs::default(), IntegerInputs::default()], work: 0 };
    output.push_alias(row, 1).unwrap();
    let singleton = Rc::new(IntegerSet::singleton(&BigInt::from(1u8)));
    output.push_alias(IntegerRow::new(vec![Rc::clone(&singleton)]), 0).unwrap();
    let ScalarOutputRows::Guard { lanes: [no, yes], .. } = output else { unreachable!() };
    assert!(no.includes(&[0, 0]) && yes.includes(&[1, 1]));
    assert!(!no.includes(&[0, 1]) && !yes.includes(&[1, 0]));
    assert_eq!(yes.0[1].len(), 1);
    assert!(Rc::ptr_eq(&yes.0[1][0], &singleton));
}

#[cfg(feature = "internal-checker")]
#[test]
fn direct_guard_cursor_requests_only_reached_ordinary_calls() {
    use super::reference::CheckerOrdinaryBoolean as Boolean;
    let name = OccurrenceOrdinal(3);
    let call = OccurrenceOrdinal(7);
    let guard = |enabled| OrdinaryGuard {
        condition: name,
        next: Some(Boolean::And(Box::new([Boolean::Constant(enabled), Boolean::Call(call)]))),
        frames: Vec::new(),
        returned: None,
        directive_before: None,
    };
    let mut roots = IntegerRoots { ordinary_comparison_work: Some(0), ..IntegerRoots::default() };
    let mut path = IntegerInputs::closed();
    let Some(GuardProgress::Done([no, yes])) = guard(false).advance(&mut path, &mut roots) else {
        panic!("dead call arm must finish without suspension");
    };
    assert!(!no.is_unreachable() && yes.is_unreachable());

    let mut path = IntegerInputs::closed();
    let mut reached = guard(true);
    assert!(matches!(reached.advance(&mut path, &mut roots), Some(GuardProgress::Call(actual)) if actual == call));
    assert!(!path.is_unreachable());
    reached.returned = Some([IntegerInputs::default(), std::mem::take(&mut path)]);
    let Some(GuardProgress::Done([no, yes])) = reached.advance(&mut path, &mut roots) else {
        panic!("returned truth rows must complete the saved compound");
    };
    assert!(no.is_unreachable() && !yes.is_unreachable());
}

#[cfg(feature = "internal-checker")]
#[test]
fn ordinary_compounds_only_evaluate_reached_rhs() {
    use super::reference::CheckerOrdinaryBoolean as Boolean;
    let input = IntegerInputs::closed();
    let roots = IntegerRoots::default();
    let mut work = 0;
    let dead_or = Boolean::Or(Box::new([Boolean::Constant(true), Boolean::Opaque]));
    let [false_lane, true_lane] = input.ordinary_boolean(&dead_or, &roots, [true, true], &mut work, None).unwrap();
    assert!(false_lane.is_unreachable());
    assert!(!true_lane.is_unreachable());
    let dead_and = Boolean::And(Box::new([Boolean::Constant(false), Boolean::Opaque]));
    let [false_lane, true_lane] = input.ordinary_boolean(&dead_and, &roots, [true, false], &mut work, None).unwrap();
    assert!(!false_lane.is_unreachable());
    assert!(true_lane.is_unreachable());
    let reached = Boolean::Not(Box::new(Boolean::Or(Box::new([Boolean::Constant(false), Boolean::Opaque]))));
    assert!(input.ordinary_boolean(&reached, &roots, [false, true], &mut work, None).is_none());
    let mut exhausted = FORMER_TRANSFER_CEILING;
    let [no, yes] = input.ordinary_boolean(&dead_or, &roots, [true, true], &mut exhausted, None).unwrap();
    assert!(no.is_unreachable() && !yes.is_unreachable());
    assert!(exhausted > FORMER_TRANSFER_CEILING);
}

#[cfg(feature = "internal-checker")]
#[test]
fn bounded_comparison_witness_aliases_respect_shared_and_distinct_rows() {
    let value = Rc::new(IntegerSet::singleton(&5.into()));
    let mut common = IntegerRow::new(vec![Rc::clone(&value)]);
    common.append_alias(0, Rc::clone(&value));
    common.append_alias(0, Rc::clone(&value));
    let mut rows = IntegerInputs(vec![common.clone(); 4]);
    let mut work = FORMER_TRANSFER_CEILING - 6;
    assert_eq!(rows.common_equal_axes_bounded(&mut work), Some(vec![(1, 0), (2, 0)]));
    assert_eq!(work, FORMER_TRANSFER_CEILING);
    common.overwrite(2, value, false);
    rows.0.push(common);
    assert_eq!(rows.common_equal_axes_bounded(&mut work), Some(vec![(1, 0)]));
    assert!(work > FORMER_TRANSFER_CEILING);
    let mut work = 0;
    assert_eq!(rows.common_equal_axes_bounded(&mut work), Some(vec![(1, 0)]));
}

#[cfg(feature = "internal-checker")]
#[test]
fn ordinary_lexical_comparison_all_relations_match_odd_even_signed_and_unsigned_points() {
    let cases = [(ScalarType::I8, -4, 1, -3), (ScalarType::I8, -4, 1, -2),
        (ScalarType::U8, 0, 5, 5), (ScalarType::U8, 0, 4, 4)];
    let relations = [BinaryOperator::Less, BinaryOperator::LessEqual, BinaryOperator::Equal,
        BinaryOperator::NotEqual, BinaryOperator::GreaterEqual, BinaryOperator::Greater];
    for (ty, min, max, offset) in cases {
        let domain = IntegerSet::from_type(&ty).unwrap()
            .keep(&BinaryOperator::GreaterEqual, &min.into()).unwrap()
            .keep(&BinaryOperator::LessEqual, &max.into()).unwrap();
        let mut row = IntegerRow::new(vec![Rc::new(domain)]);
        row.test_append_affine(0, Rc::new(IntegerAffineTransform { reflected: true, offset: offset.into() })).unwrap();
        let input = IntegerInputs(vec![row]);
        for operator in &relations {
            let relation = IntegerRelation::from_operator(operator).unwrap();
            for (axes, reversed) in [([0, 1], false), ([1, 0], true)] {
                let mut work = 0;
                let [not, yes] = input.ordinary_comparison(axes, relation, [true, true], &mut work).unwrap();
                for x in min..=max {
                    let y = offset - x;
                    let pair = [i128::from(x), i128::from(y)];
                    let expected = relation.accepts(if reversed { y.cmp(&x) } else { x.cmp(&y) });
                    assert_eq!(yes.includes_signed(&pair), expected);
                    assert_eq!(not.includes_signed(&pair), !expected);
                }
            }
        }
    }
}

#[cfg(feature = "internal-checker")]
#[test]
fn affine_overwrite_reanchors_a_promoted_old_anchor_behind_members() {
    let domain = IntegerSet::from_type(&ScalarType::U8).unwrap()
        .keep(&BinaryOperator::LessEqual, &4.into()).unwrap();
    let mut row = IntegerRow::new(vec![Rc::new(domain)]);
    row.test_append_affine(0, Rc::new(IntegerAffineTransform { reflected: true, offset: 4.into() })).unwrap();
    row.test_append_affine(1, Rc::new(IntegerAffineTransform { reflected: false, offset: 1.into() })).unwrap();
    row.append_alias(0, Rc::clone(&row[0]));
    let mut inputs = IntegerInputs(vec![row]);
    let mut work = 0;
    inputs.overwrite_affine(0, &Rc::new(IntegerSet::singleton(&7.into())), true, &mut work).unwrap();
    assert_eq!(inputs.0[0].affine_classes().next().unwrap().anchor, 1);
    assert_eq!(inputs.0[0].entry.as_deref(), Some(&ProjectedEntry::Linked(3)));
    inputs.restrict_axis(2, &IntegerSet::singleton(&2.into()));
    assert!(inputs.includes_signed(&[7, 1, 2, 3]));
    assert!(!inputs.includes_signed(&[7, 1, 2, 0]));
    assert_eq!(inputs.0[0].entry_domain(0).singleton_value(), Some(&3.into()));
    inputs.0[0].truncate(2);
    assert!(inputs.0[0].affine.is_none());
    assert_eq!(inputs.0[0].entry_domain(0).singleton_value(), Some(&3.into()));
}

#[cfg(feature = "internal-checker")]
#[test]
fn affine_overwrite_fails_closed_without_required_projected_snapshot() {
    let domain = IntegerSet::from_type(&ScalarType::U8).unwrap()
        .keep(&BinaryOperator::LessEqual, &4.into()).unwrap();
    let mut row = IntegerRow::new(vec![Rc::new(domain)]);
    row.test_append_affine(0, Rc::new(IntegerAffineTransform { reflected: true, offset: 4.into() })).unwrap();
    let mut available = 0;
    assert!(row.prepare_affine_overwrite(0, true, &mut available).is_none());
    let mut exhausted = FORMER_TRANSFER_CEILING;
    assert!(row.prepare_affine_overwrite(0, false, &mut exhausted).is_some());
    assert!(exhausted > FORMER_TRANSFER_CEILING);
    assert_eq!(row.affine_classes().next().unwrap().anchor, 0);
    assert!(row.entry.is_none());
}

#[test]
fn affine_class_pair_receipts_do_not_overwrite_a_mismatched_dependent_domain() {
    let mut row = IntegerRow::new(vec![Rc::new(IntegerSet::from_type(&ScalarType::I8).unwrap())]);
    let transform = Rc::new(IntegerAffineTransform { reflected: true, offset: (-1).into() });
    row.test_append_affine(0, transform).unwrap();
    let set = |number: i8| Rc::new(IntegerSet::singleton(&number.into()));
    let mut inconsistent = row.clone();
    assert_eq!(inconsistent.replace_pair([1, 0], [set(2), set(3)]), None);
    assert_eq!(row.replace_pair([1, 0], [set(2), set(-3)]), Some(()));
    assert_eq!(row[0], set(-3));
    assert_eq!(row[1], set(2));
}

#[test]
fn affine_disjunction_preflights_three_piece_require_witness() {
    let [zero, one, two, three, four, five] = [0, 1, 2, 3, 4, 5].map(BigInt::from);
    let equal = IntegerRelation::from_operator(&BinaryOperator::Equal).unwrap();
    let cuts = IntegerCutUnion::new((equal, &one), (equal, &three), (&zero, &five));
    assert_eq!(cuts.max_added_intervals(), 2);
    let domain = IntegerSet::from_type(&ScalarType::U8).unwrap().keep(&BinaryOperator::LessEqual, &four).unwrap();
    let mut row: IntegerRow = std::iter::once(Rc::new(domain)).collect();
    row.test_append_affine(0, Rc::new(IntegerAffineTransform { reflected: true, offset: four })).unwrap();
    let paths = IntegerInputs(vec![row; 8]);

    let mut work = FORMER_TRANSFER_CEILING - 8 * (2 + 4);
    assert_eq!(paths.charge_affine_disjunction(1, &cuts, true, &mut work), Some(()));
    assert_eq!(work, FORMER_TRANSFER_CEILING);
    let witness = paths.disjunction_failure_witness(1, &cuts);
    assert_eq!(witness.0.len(), 8);
    for row in &witness.0 {
        assert_eq!(row[0].interval_count(), 3);
        assert_eq!(row[1].interval_count(), 3);
        assert!(row[0].keep(&BinaryOperator::Equal, &two).unwrap().singleton_value().is_some());
    }
    let mut work = FORMER_TRANSFER_CEILING - 8 * (2 + 4) + 1;
    assert_eq!(paths.charge_affine_disjunction(1, &cuts, true, &mut work), Some(()));
    assert_eq!(work, FORMER_TRANSFER_CEILING + 1);
}

#[test]
fn directive_disjunction_filter_keeps_original_witness_without_building_the_other_side() {
    let [zero, one, nine] = [0, 1, 9].map(BigInt::from);
    let ge = IntegerRelation::from_operator(&BinaryOperator::GreaterEqual).unwrap();
    let less = IntegerRelation::from_operator(&BinaryOperator::Less).unwrap();
    let greater = IntegerRelation::from_operator(&BinaryOperator::Greater).unwrap();
    let all = IntegerCutUnion::new((ge, &zero), (less, &zero), (&zero, &nine));
    let none = IntegerCutUnion::new((less, &zero), (greater, &nine), (&zero, &nine));
    let excluding_one = IntegerCutUnion::new((less, &zero), (greater, &one), (&zero, &nine));
    let axis = Rc::new(IntegerSet::singleton(&one));
    let mut active = IntegerInputs::from_cells(vec![vec![axis.clone()]]);
    let storage = active.0.as_ptr();
    assert!(active.disjunction_failure_witness(0, &all).is_unreachable());
    assert!(active.narrow_disjunction_or_witness(0, &all).is_unreachable());
    assert_eq!(active.0.as_ptr(), storage);
    let witness = active.disjunction_failure_witness(0, &none);
    assert!(Rc::ptr_eq(&witness.0[0][0], &axis));
    assert_eq!(active.0.as_ptr(), storage);
    let witness = active.narrow_disjunction_or_witness(0, &excluding_one);
    assert!(active.is_unreachable());
    assert_eq!(witness.0.as_ptr(), storage);
    assert!(Rc::ptr_eq(&witness.0[0][0], &axis));
    let mut active = IntegerInputs::from_cells(vec![vec![axis.clone()]]);
    let storage = active.0.as_ptr();
    let witness = active.narrow_disjunction_or_witness(0, &none);
    assert!(active.is_unreachable());
    assert_eq!(witness.0.as_ptr(), storage);
    assert!(Rc::ptr_eq(&witness.0[0][0], &axis));
}

#[cfg(feature = "internal-checker")]
#[test]
fn ordered_root_partition_reuses_original_one_sided_rows_and_axes() {
    let [zero, one, two, three, nine] = [0, 1, 2, 3, 9].map(BigInt::from);
    let less = IntegerRelation::from_operator(&BinaryOperator::Less).unwrap();
    let greater = IntegerRelation::from_operator(&BinaryOperator::Greater).unwrap();
    let accepted = IntegerCutUnion::new((less, &one), (greater, &three), (&zero, &nine));
    let at = |point| Rc::new(IntegerSet::singleton(point));
    let outer = at(&zero);
    let other_outer = at(&nine);
    let middle = at(&two);
    let other_middle = at(&three);
    let untouched = at(&nine);
    let passing = IntegerInputs::from_cells(vec![vec![outer.clone(), untouched.clone()], vec![other_outer.clone(), untouched.clone()]]);
    let before = passing.0.as_ptr();
    let (passing, failing) = passing.split_partition(0, &accepted);
    assert!(failing.is_unreachable());
    assert_eq!(passing.0.as_ptr(), before);
    assert!(Rc::ptr_eq(&passing.0[0][0], &outer) && Rc::ptr_eq(&passing.0[1][0], &other_outer));
    let failing = IntegerInputs::from_cells(vec![vec![middle.clone(), untouched.clone()], vec![other_middle, untouched.clone()]]);
    let before = failing.0.as_ptr();
    let (passing, failing) = failing.split_partition(0, &accepted);
    assert!(passing.is_unreachable());
    assert_eq!(failing.0.as_ptr(), before);
    assert!(Rc::ptr_eq(&failing.0[0][0], &middle) && Rc::ptr_eq(&failing.0[1][1], &untouched));
    let mixed = IntegerInputs::from_cells(vec![vec![outer.clone(), untouched.clone()], vec![middle.clone(), untouched.clone()]]);
    let before = mixed.0.as_ptr();
    let (passing, failing) = mixed.split_partition(0, &accepted);
    assert_eq!(passing.0.as_ptr(), before);
    assert!(Rc::ptr_eq(&passing.0[0][0], &outer) && Rc::ptr_eq(&failing.0[0][0], &middle));
    assert!(Rc::ptr_eq(&passing.0[0][1], &untouched) && Rc::ptr_eq(&failing.0[0][1], &untouched));
}

#[cfg(test)]
#[cfg(feature = "internal-checker")]
#[test]
fn projected_pair_sweep_matches_sparse_rectangles_and_scales_by_boundaries() {
    let mask_set = |bits: u16| {
        let points = (0..12).filter(|bit| bits & (1u16 << bit) != 0)
            .map(|bit| IntegerSet::singleton(&BigInt::from(bit - 6))).collect::<Vec<_>>();
        Rc::new(IntegerSet::union(points.iter()))
    };
    let piece = |anchor, inputs| IntegerPairReturnPartition {
        orders:Vec::new(),span: super::ByteSpan { start: 0, end: 0 }, anchor, inputs,
        output: IntegerPairPartitionOutput::InputAlias(0),
    };
    let mut rng = 21u32;
    let mut next = || { rng = rng.wrapping_mul(1664525).wrapping_add(1013904223); (rng >> 9) as u16 };
    for case in 0..1_000 {
        let a = (next() & 0xfff) | 1;
        let b = (next() & 0xfff) | 1;
        let [x, y] = [mask_set(a), mask_set(b)];
        let anchor = if case % 2 == 0 { 0 } else { usize::from(u16::MAX) + 2 };
        let mut pieces = (0..(next() % 14)).map(|_| piece(anchor,
            [mask_set(next() & a), mask_set(next() & b)])).collect::<Vec<_>>();
        if case % 4 == 0 { pieces.push(piece(anchor, [Rc::clone(&x), Rc::clone(&y)])); }
        let pair = ProjectedIntegerPair { caller_axes: [0, 1], pieces };
        let expected = (-6..6).map(BigInt::from).filter(|v| x.contains(v)).all(|a|
            (-6..6).map(BigInt::from).filter(|v| y.contains(v)).all(|b|
                pair.pieces.iter().any(|p| p.inputs[0].contains(&a) && p.inputs[1].contains(&b))));
        assert_eq!(covers_pair_inputs(&pair, [&x, &y], anchor, &mut 0), Some(expected), "case {case}");
    }

    let mut prior = None;
    let y = mask_set(0b1000_1111_0011);
    let anchor = usize::from(u16::MAX) + 2;
    for count in [128usize, 1_024, 8_192, 65_537] {
        let pieces = (0..count).map(|point| piece(anchor,
            [Rc::new(IntegerSet::singleton(&BigInt::from(point * 2))), Rc::clone(&y)])).collect::<Vec<_>>();
        let x = IntegerSet::union(pieces.iter().map(|piece| piece.inputs[0].as_ref()));
        let mut pair = ProjectedIntegerPair { caller_axes: [0, 1], pieces };
        let mut work = 0;
        assert_eq!(covers_pair_inputs(&pair, [&x, &y], anchor, &mut work), Some(true));
        if let Some(prior) = prior { assert!(work <= 14 * prior, "{count}: {work} vs {prior}"); }
        prior = Some(work);
        pair.pieces.remove(count / 2);
        assert_eq!(covers_pair_inputs(&pair, [&x, &y], anchor, &mut 0), Some(false));
        pair.pieces.push(piece(anchor - 1, [Rc::new(IntegerSet::singleton(&0.into())), Rc::clone(&y)]));
        assert_eq!(covers_pair_inputs(&pair, [&x, &y], anchor, &mut 0), None);
    }
}

#[test]
fn projected_pair_preserves_caller_rows_beyond_the_old_u16_limit() {
    let former_limit = usize::from(u16::MAX);
    let small = Rc::new(IntegerSet::singleton(&3.into()));
    let last = Rc::new(IntegerSet::singleton(&97.into()));
    let other = Rc::new(IntegerSet::singleton(&51.into()));
    let mut caller = IntegerInputs::from_cells(
        (0..former_limit + 2).map(|index| vec![Rc::clone(if index == former_limit + 1 { &last } else { &small }),
            Rc::clone(&other)]).collect(),
    );
    let mut argument = ProjectedIntegerArgument {
        ty: &ScalarType::I32, caller_axis: 0, slot: 0, path: &caller,
        companion: ProjectedCompanion::Independent { ty: &ScalarType::I32, axis: 1 }, affine_work: None,
    };
    let (projected, correlated) = argument.pair_projection_rows([0, 1]).unwrap();
    assert!(!correlated);
    assert_eq!(projected.row_count(), former_limit + 2);
    for (index, row) in projected.0.iter().enumerate() {
        assert_eq!(row.projected_from, index + 1);
        assert!(Rc::ptr_eq(&row[0], &caller.0[index][0]));
        assert!(Rc::ptr_eq(&row[1], &caller.0[index][1]));
    }
    let edge = projected.0.last().unwrap();
    let retained = edge.projected_from.checked_sub(1).unwrap();
    let saved = caller.0.remove(retained);
    assert_eq!(saved[0].singleton_value(), Some(&97.into()));
}

#[test]
fn actual_call_projection_accepts_only_the_same_singleton_in_every_row() {
    let one = BigInt::from(1);
    let two = BigInt::from(2);
    let coordinate = |value| Rc::new(IntegerSet::singleton(value));
    let same = IntegerInputs::from_cells(vec![vec![coordinate(&one)], vec![coordinate(&one)]]);
    assert_eq!(same.singleton_at(0), Some(&one));
    let distinct = IntegerInputs::from_cells(vec![vec![coordinate(&one)], vec![coordinate(&two)]]);
    assert_eq!(distinct.singleton_at(0), None);
    let broad = IntegerInputs::from_cells(vec![vec![Rc::new(IntegerSet::from_type(&ScalarType::U8).unwrap())]]);
    assert_eq!(broad.singleton_at(0), None);
    assert_eq!(IntegerInputs::default().singleton_at(0), None);
}

#[test]
fn projected_axis_restriction_reuses_unchanged_rc_and_preserves_correlated_rows() {
    let range = |first: u8, last: u8| {
        IntegerSet::from_type(&ScalarType::U8).unwrap()
            .keep(&BinaryOperator::GreaterEqual, &BigInt::from(first)).unwrap()
            .keep(&BinaryOperator::LessEqual, &BigInt::from(last)).unwrap()
    };
    let untouched = Rc::new(range(1, 2));
    let to_change = Rc::new(range(4, 10));
    let to_drop = Rc::new(range(12, 15));
    let untouched_other = Rc::new(range(50, 50));
    let changed_other = Rc::new(range(60, 60));
    let dropped_other = Rc::new(range(70, 70));
    let survivors = Rc::new(range(1, 2).join(range(5, 5)).join(range(7, 8)));
    assert!(!Rc::ptr_eq(&untouched, &survivors));
    let mut input = IntegerInputs::from_cells(vec![
        vec![Rc::clone(&untouched), Rc::clone(&untouched_other)],
        vec![Rc::clone(&to_change), Rc::clone(&changed_other)],
        vec![Rc::clone(&to_drop), Rc::clone(&dropped_other)],
    ]);
    input.restrict_axis(0, &survivors);
    let [first, second] = input.0.as_slice() else { panic!("expected two retained rows"); };
    assert!(Rc::ptr_eq(&first[0], &untouched));
    assert!(Rc::ptr_eq(&first[1], &untouched_other));
    assert!(!Rc::ptr_eq(&second[0], &to_change));
    assert_eq!(*second[0], range(5, 5).join(range(7, 8)));
    assert!(Rc::ptr_eq(&second[1], &changed_other));
}

#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn guarded_output_cut_pairs_match_small_closed_integer_ranges() {
    use BinaryOperator::{Equal, Greater, GreaterEqual, Less, LessEqual, NotEqual};
    let relations = [Equal, Greater, GreaterEqual, Less, LessEqual, NotEqual]
        .map(|op| IntegerRelation::from_operator(&op).unwrap());
    let points: Vec<_> = (-3..=3).map(BigInt::from).collect();
    for left in &points {
        for right in &points {
            for a in relations {
                for b in relations {
                    let query = ForbiddenCutPair::new((a, left), (b, right));
                    for lo in 0..points.len() {
                        for hi in lo..points.len() {
                            let expected = points[lo..=hi].iter().any(|n|
                                a.accepts(n.cmp(left)) && b.accepts(n.cmp(right)));
                            assert_eq!(query.hits(&points[lo], &points[hi]), expected);
                        }
                    }
                }
            }
        }
    }
    let wide = BigInt::from(1u128 << 64);
    let previous = &wide - 1u8;
    assert!(consecutive_integer_cuts(&previous, &wide));
    assert!(consecutive_integer_cuts(&(-&wide), &(-&previous)));
    assert!(!consecutive_integer_cuts(&(&previous - 1u8), &wide));
}

#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn strict_peer_typed_tuple_requires_both_axes_in_one_unchanged_return_row() {
    let binding = |offset| ReferenceBindingId {
        source: wosy_syntax::SourceIdentity::new("local".into(), "demo".into(), "src/main.w".into(), "tuple-row".into()),
        function_span: super::ByteSpan::new(0, 9),
        declaration_span: super::ByteSpan::new(offset, offset + 1),
        block_span: super::ByteSpan::new(4, 9),
        kind: super::ReferenceBindingKind::Declared,
    };
    let first = binding(1);
    let second = binding(2);
    let decoy = binding(3);
    let returned = BigInt::from(7);
    let path = IntegerReturningPath {
        span: super::ByteSpan::new(0, 0),
        value: IntegerReturn::Const(&returned),
        ty: &ScalarType::I16,
        state: IntegerInputs::from_cells(vec![
            vec![Rc::new(IntegerSet::singleton(&BigInt::from(1))), Rc::new(IntegerSet::singleton(&BigInt::from(-8)))],
            vec![Rc::new(IntegerSet::singleton(&BigInt::from(2))), Rc::new(IntegerSet::singleton(&BigInt::from(-3)))],
        ]),
        axes: vec![&first, &second],
    };
    fn singleton<'a>(binding: &'a ReferenceBindingId, value: &'a BigInt) -> ImmutableEntryRange<'a> {
        ImmutableEntryRange { binding, lower: value, upper: value }
    }
    let one = BigInt::from(1);
    let minus_eight = BigInt::from(-8);
    let minus_three = BigInt::from(-3);
    assert!(path.covers_immutable_entry_domain(singleton(&first, &one), Some(singleton(&second, &minus_eight))));
    assert!(!path.covers_immutable_entry_domain(singleton(&first, &one), Some(singleton(&second, &minus_three))));
    assert!(!path.covers_immutable_entry_domain(singleton(&first, &one), Some(singleton(&decoy, &minus_eight))));
}

#[cfg(all(test, feature = "internal-checker"))]
#[test]
fn proof_show_output_union_is_lazy_and_exact_for_disconnected_aliases() {
    let binding = ReferenceBindingId {
        source: wosy_syntax::SourceIdentity::new("local".into(), "demo".into(), "src/main.w".into(), "show-union".into()),
        function_span: super::ByteSpan::new(0, 9),
        declaration_span: super::ByteSpan::new(1, 2),
        block_span: super::ByteSpan::new(4, 9),
        kind: super::ReferenceBindingKind::Declared,
    };
    let literal = |value| IntegerSet::singleton(&BigInt::from(value));
    let values = literal(-1).join(literal(1));
    let alias = IntegerReturningPath {
        span: super::ByteSpan::new(0, 0),
        value: IntegerReturn::Alias(&binding), ty: &ScalarType::I16,
        state: IntegerInputs::from_cells(vec![vec![Rc::new(values)]]), axes: vec![&binding],
    };
    let relation = |operator| IntegerRelation::from_operator(&operator).unwrap();
    let zero = BigInt::from(0);
    let minus_one = BigInt::from(-1);
    let show = IntegerShowOutput::Disjunction([(relation(BinaryOperator::Less), zero.clone()), (relation(BinaryOperator::Greater), zero.clone())]);
    let mut allowed = None;
    assert_eq!(alias.shows_output_with_bound(relation(BinaryOperator::Less), &zero, Some(&show), None, &mut allowed), Some(false));
    assert!(allowed.is_none());

    let constant = IntegerReturningPath {
        span: super::ByteSpan::new(0, 0),
        value: IntegerReturn::Const(&minus_one), ty: &ScalarType::I16,
        state: IntegerInputs(vec![IntegerRow::default()]), axes: Vec::new(),
    };
    assert_eq!(constant.shows_output_with_bound(relation(BinaryOperator::Less), &zero, Some(&show), None, &mut allowed), Some(true));
    assert!(allowed.is_none());

    assert_eq!(alias.shows_output_with_bound(relation(BinaryOperator::NotEqual), &zero, Some(&show), None, &mut allowed), Some(true));
    assert!(allowed.is_some());
}

#[test]
fn symbolic_local_overwrite_preserves_the_other_members_of_a_value_class() {
    let old = Rc::new(IntegerSet::from_type(&ScalarType::I8).unwrap());
    let zero = Rc::new(IntegerSet::singleton(&BigInt::from(0)));
    let one = Rc::new(IntegerSet::singleton(&BigInt::from(1)));
    let mut row = IntegerRow::new(vec![Rc::clone(&old), Rc::clone(&old)]);
    row.append_alias(1, Rc::clone(&old));
    row.append_alias(0, Rc::clone(&old));
    row.append_alias(2, Rc::clone(&old));
    row.append_alias(2, Rc::clone(&old));
    let mut detached = row.clone();
    detached.overwrite(2, Rc::clone(&zero), false);
    assert_eq!(detached.equal_axes(), &[(3, 0), (4, 1), (5, 1)]);
    detached.overwrite(1, Rc::clone(&one), false);
    assert_eq!(detached.equal_axes(), &[(3, 0), (5, 4)]);
    detached.replace_domain(5, Rc::clone(&zero));
    assert!(Rc::ptr_eq(&detached[0], &old));
    assert!(Rc::ptr_eq(&detached[1], &one));
    assert!(Rc::ptr_eq(&detached[2], &zero));
    assert!(Rc::ptr_eq(&detached[4], &zero));
    assert!(Rc::ptr_eq(&detached[5], &zero));
    detached.truncate(4);
    assert_eq!(detached.equal_axes(), &[(3, 0)]);
    detached.overwrite(3, zero, false);
    assert!(detached.equal_axes.is_none());
    assert_eq!(row.equal_axes(), &[(2, 1), (3, 0), (4, 1), (5, 1)]);
}

#[test]
fn symbolic_projected_entry_survives_rebinding_and_expired_copies() {
    let old = Rc::new(IntegerSet::from_type(&ScalarType::I8).unwrap());
    let zero = Rc::new(IntegerSet::singleton(&BigInt::from(0)));
    let negative = Rc::new(old.keep(&BinaryOperator::Less, &BigInt::from(0)).unwrap());
    let mut row = IntegerRow::new(vec![Rc::clone(&old)]);
    row.append_alias(0, Rc::clone(&old));
    row.append_alias(1, Rc::clone(&old));
    row.overwrite(0, Rc::clone(&zero), true);
    assert!(row.entry_alias(0, 1) && row.entry_alias(0, 2));
    assert!(!row.entry_alias(0, 0));
    row.overwrite(1, Rc::clone(&zero), false);
    row.replace_domain(2, Rc::clone(&negative));
    assert!(Rc::ptr_eq(row.entry_domain(0), &negative));
    row.truncate(2);
    assert!(Rc::ptr_eq(row.entry_domain(0), &negative));
    assert!(!row.entry_alias(0, 1));
    row.overwrite(0, Rc::clone(&zero), true);
    assert!(Rc::ptr_eq(row.entry_domain(0), &negative));
    assert!(Rc::ptr_eq(&row[0], &zero));
}

#[cfg(feature = "internal-checker")]
mod projected_history_cursor;
#[cfg(feature = "internal-checker")]
pub(super) use projected_history_cursor::{drive_finite_history, ExactGroupedExecution, FiniteHistoryCall};

#[cfg(all(test, feature = "internal-checker"))]
thread_local! { pub(super) static PROJECTED_ITEM_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }
