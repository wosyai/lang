use super::*;
use crate::scalar::reference::{BlockOrdinal, OccurrenceEdge, OccurrenceNode, OccurrenceParent, PlainNameIdentity};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct Envelope {
    pub(super) low: BigInt,
    pub(super) high: BigInt,
}

impl Envelope {
    fn whole(ty: &ScalarType) -> Option<Self> {
        let (low, high) = super::super::typecheck::integer_bounds(ty)?;
        Some(Self { low, high })
    }

    fn exact(value: BigInt) -> Self {
        Self { low: value.clone(), high: value }
    }

    fn hull(self, rhs: Self) -> Self {
        Self { low: self.low.min(rhs.low), high: self.high.max(rhs.high) }
    }

    fn fit(self, ty: &ScalarType) -> Option<Self> {
        let full = Self::whole(ty)?;
        Some(if self.low < full.low || self.high > full.high { full } else { self })
    }

    fn binary(self, op: &super::super::BinaryOperator, rhs: Self, ty: &ScalarType) -> Option<Self> {
        use super::super::BinaryOperator::*;
        let bounds = match op {
            Add => Self { low: self.low + rhs.low, high: self.high + rhs.high },
            Subtract => Self { low: self.low - rhs.high, high: self.high - rhs.low },
            Multiply => {
                if self.low == self.high && rhs.low == rhs.high {
                    Self::exact(self.low * rhs.low)
                } else {
                    // Integer multiplication is monotone in either operand
                    // while the other operand is fixed. Extrema occur at a corner.
                    let a = &self.low * &rhs.low;
                    let b = &self.low * &rhs.high;
                    let c = &self.high * &rhs.low;
                    let d = &self.high * &rhs.high;
                    let corners = [a, b, c, d];
                    Self {
                        low: corners.iter().min()?.clone(),
                        high: corners.iter().max()?.clone(),
                    }
                }
            }
            Divide | Remainder if rhs.low == rhs.high && rhs.low.bits() != 0 => {
                // Signed division truncates toward zero. A negative divisor
                // reverses the endpoints; never infer from MIN / -1.
                let entire = Self::whole(ty)?;
                if rhs.low == BigInt::from(-1) && self.low <= entire.low {
                    return Some(entire);
                }
                if matches!(op, Divide) {
                    let a = self.low / &rhs.low;
                    let b = self.high / &rhs.low;
                    if a <= b { Self { low: a, high: b } } else { Self { low: b, high: a } }
                } else if self.low == self.high {
                    Self::exact(self.low % rhs.low)
                } else {
                    // The remainder has the dividend's sign and magnitude
                    // strictly smaller than the absolute divisor.
                    let zero = BigInt::from(0);
                    let limit = if rhs.low < zero { -rhs.low } else { rhs.low } - 1u8;
                    let low = self.low.min(zero.clone()).max(-&limit);
                    let high = self.high.max(zero).min(limit);
                    Self { low, high }
                }
            }
            Divide | Remainder => Self::whole(ty)?,
            _ => return None,
        };
        bounds.fit(ty)
    }
}

// Integer slots always have a typed interval. A Boolean slot uses None
// for either value and a singleton 0/1 when a branch fixes its value.
pub(super) type Inputs = Vec<Option<Envelope>>;
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct RangeRow {
    formals: Inputs,
    snapshots: std::collections::BTreeMap<usize, Envelope>,
}

impl From<Inputs> for RangeRow {
    fn from(formals: Inputs) -> Self { Self { formals, snapshots: Default::default() } }
}

impl std::ops::Deref for RangeRow {
    type Target=Inputs;
    fn deref(&self)->&Inputs { &self.formals }
}

impl std::ops::DerefMut for RangeRow {
    fn deref_mut(&mut self)->&mut Inputs { &mut self.formals }
}

type Key = (PreparedCallable, Rc<RangeRow>, bool);
type Lanes = Option<Rc<RangeRow>>;
type SnapshotKey = (Key, OccurrenceOrdinal, Need);

// Constructed only from a prepared call occurrence and its dominating guards.
pub(super) struct IncomingRangeEdge {
    caller: PreparedCallable,
    callee: PreparedCallable,
    pub(super) site: OccurrenceOrdinal,
    pub(super) inputs: Option<Inputs>,
}

/// Bounds only on the ordered integer slots explicitly requested on a
/// prepared source edge. None denotes a genuinely eliminated arrival;
/// these facts never stand in for a complete mixed-type input frame.
pub(super) struct ProjectedIncomingIntegers {
    pub(super) site:OccurrenceOrdinal,
    pub(super) ranges:Option<Vec<Envelope>>,
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Need { Int, Bool(bool) }

#[derive(Clone)]
enum Answer { Int(Option<Envelope>), Bool(Lanes) }

impl Answer {
    fn bound(self) -> Option<Envelope> { if let Self::Int(bound) = self { bound } else { None } }
    fn lanes(self) -> Option<Lanes> { if let Self::Bool(lanes) = self { Some(lanes) } else { None } }
}

#[derive(Clone, Copy)]
struct Frame<'a> {
    body: &'a FunctionCallSites,
    target: PreparedCallable,
    ids: &'a [ReferenceBindingId],
    arrival: bool,
    stable_locals: bool,
}

impl<'a> Frame<'a> {
    fn formal(&self, e: OccurrenceOrdinal) -> Option<usize> {
        let PlainNameIdentity::Lexical(binding) = self.body.prepared_plain_name(e)? else { return None; };
        self.ids.iter().position(|formal| formal == binding)
    }

    fn output(&self, block: BlockOrdinal) -> Option<OccurrenceOrdinal> {
        let [item] = self.body.structure.blocks.get(block.0)?.items.as_slice() else { return None; };
        let BlockItemKind::FinalOutput(slot) = item.kind else { return None; };
        (slot.output == 0).then_some(slot.expression)
    }

    fn returning_output(&self, root: BlockOrdinal) -> Option<OccurrenceOrdinal> {
        // The normal-arrival query observes only paths that actually
        // returned. On those paths a checked by-value initializer has
        // executed. This is not a claim that its call was pure or total.
        if !self.arrival
            && (!self.body.checker_pure_calling_frame()
                || !self.body.structure.module_storage_uses.is_empty()
                || !self.body.callable_escapes.is_empty()
                || self.body.structure.blocks.iter().any(|block| block.unsafe_context))
        {
            return self.output(root);
        }
        // A closed scalar proof may follow the original immutable bindings
        // to the returned operand. The typed initializer checks below only
        // authorize the value flow, never any runtime effect or caller fact.
        let items=&self.body.structure.blocks.get(root.0)?.items;
        let (tail,initializers)=items.split_last()?;
        let BlockItemKind::FinalOutput(slot)=tail.kind else { return None; };
        if slot.output!=0 { return None; }
        for item in initializers {
            let BlockItemKind::Binding(binding)=&item.kind else { return None; };
            let ([receiver], BindingInitialization::Outputs(outputs))=
                (binding.receivers(),&binding.initialization) else { return None; };
            if receiver.position!=0 || receiver.contextual_storage.is_some()
                || !(is_integer_type(&receiver.ty) || receiver.ty==ScalarType::Bool)
                || !outputs.secondary.is_empty()
                || self.body.structure.checked_types.expressions.get(&outputs.primary)!=Some(&receiver.ty)
                || self.body.structure.edges.get(&(OccurrenceParent::Block(root),
                    OccurrenceEdge::BindingRoot { item:item.position,output:0 }))
                    !=Some(&OccurrenceNode::Expression(outputs.primary))
            {return None;}
        }
        Some(slot.expression)
    }

    fn conditional(&self, e: OccurrenceOrdinal) -> Option<(OccurrenceOrdinal, OccurrenceOrdinal, OccurrenceOrdinal)> {
        let ConditionalRegion::Value { condition, then_block, else_block, resume, .. } = self.body.conditionals.get(&e)? else { return None; };
        if *resume != e || self.body.structure.checked_types.expressions.get(condition)? != &ScalarType::Bool {
            return None;
        }
        Some((*condition, self.returning_output(*then_block)?, self.returning_output(*else_block)?))
    }
}

/// A typed by-value initializer from this exact lexical owner. Only
/// bindings neither written nor addressed anywhere in the frame enter
/// the index. An initializer still needs to be understood by the existing
/// range evaluation; having an occurrence is not evidence of its value.
type LocalKey = (ByteSpan, ByteSpan);

struct FrameBindings {
    stable_formals: bool,
    altered: HashSet<LocalKey>,
    locals: std::cell::OnceCell<Option<HashMap<LocalKey, OccurrenceOrdinal>>>,
    aliases: HashMap<OccurrenceOrdinal, Option<usize>>,
}

fn lexical_key(binding: &ReferenceBindingId) -> LocalKey {
    (binding.block_span, binding.declaration_span)
}

impl FrameBindings {
    fn prepare(body: &FunctionCallSites, ids: &[ReferenceBindingId]) -> Option<Self> {
        use crate::scalar::reference::{DirectDestinationIdentity, NamedPlaceRootIdentity};
        if body.structure.blocks.iter().any(|block| block.unsafe_context) { return None; }
        let mut altered = HashSet::new();
        for at in (0..body.occurrences.len()).map(OccurrenceOrdinal) {
            if let Some(DirectDestinationIdentity::Existing(binding)) = body.prepared_direct_destination(at) {
                altered.insert(lexical_key(binding));
            }
            if let Some(NamedPlaceRootIdentity::Lexical(binding)) = body.prepared_named_place_root(at) {
                altered.insert(lexical_key(binding));
            }
        }
        let stable_formals = !ids.iter().any(|id| altered.contains(&lexical_key(id)));
        Some(Self { stable_formals, altered, locals: std::cell::OnceCell::new(), aliases: HashMap::new() })
    }

    fn local(&self, body: &FunctionCallSites, key: LocalKey) -> Option<OccurrenceOrdinal> {
        self.locals.get_or_init(|| self.index_locals(body)).as_ref()?.get(&key).copied()
    }

    fn index_locals(&self, body: &FunctionCallSites) -> Option<HashMap<LocalKey, OccurrenceOrdinal>> {
        let structure = &body.structure;
        let mut locals = HashMap::new();
        for (ordinal, block) in structure.blocks.iter().enumerate() {
            for item in &block.items {
                let BlockItemKind::Binding(binding) = &item.kind else { continue; };
                let ([receiver], BindingInitialization::Outputs(outputs)) =
                    (binding.receivers(), &binding.initialization) else { continue; };
                if receiver.position != 0 || receiver.contextual_storage.is_some()
                    || !(is_integer_type(&receiver.ty) || receiver.ty == ScalarType::Bool)
                    || !outputs.secondary.is_empty()
                    || structure.checked_types.expressions.get(&outputs.primary) != Some(&receiver.ty)
                { continue; }
                let owner = OccurrenceParent::Block(BlockOrdinal(ordinal));
                let edge = OccurrenceEdge::BindingRoot { item: item.position, output: 0 };
                if structure.edges.get(&(owner,edge)) != Some(&OccurrenceNode::Expression(outputs.primary)) {
                    return None;
                }
                let key = (block.span, receiver.span);
                if !self.altered.contains(&key) && locals.insert(key, outputs.primary).is_some() { return None; }
            }
        }
        Some(locals)
    }
}

pub(super) struct PreparedEnvelopes<'a> {
    project: &'a ScalarProject,
    calls: &'a ProjectCallSiteResults,
    integer: HashMap<Key, Answer>,
    boolean: HashMap<(Key,bool), Answer>,
    bindings: HashMap<PreparedCallable, Option<FrameBindings>>,
    snapshots: HashMap<SnapshotKey, Answer>,
    #[cfg(test)]
    work: [usize;3],
}

impl<'a> PreparedEnvelopes<'a> {
    pub(super) fn new(project: &'a ScalarProject, calls: &'a ProjectCallSiteResults) -> Self {
        Self { project, calls, integer: HashMap::new(), boolean: HashMap::new(), bindings: HashMap::new(),
            snapshots: HashMap::new(),
            #[cfg(test)]
            work: [0;3],
        }
    }

    fn bindings(&mut self, frame: Frame<'a>) -> Option<&mut FrameBindings> {
        if !frame.stable_locals { return None; }
        self.bindings.entry(frame.target).or_insert_with(|| FrameBindings::prepare(frame.body,frame.ids)).as_mut()
    }

    fn snapshot(
        &mut self, frame: Frame<'a>, binding: &ReferenceBindingId, read: OccurrenceOrdinal, ty: &ScalarType,
    ) -> Option<OccurrenceOrdinal> {
        if !frame.stable_locals || binding.kind != super::super::ReferenceBindingKind::Declared { return None; }
        let owner = self.project.modules.get(frame.target.0)?;
        let ScalarItem::Function(declaration) = owner.items.get(frame.target.1)? else { return None; };
        if binding.source != owner.source || binding.function_span != declaration.span { return None; }
        let snapshot = self.bindings(frame)?.local(frame.body,lexical_key(binding))?;
        (snapshot.0 < read.0 && frame.body.structure.checked_types.expressions.get(&snapshot) == Some(ty)).then_some(snapshot)
    }

    fn snapshot_expression(&mut self, frame: Frame<'a>, read: OccurrenceOrdinal, ty: &ScalarType) -> Option<OccurrenceOrdinal> {
        let PlainNameIdentity::Lexical(binding) = frame.body.prepared_plain_name(read)? else { return None; };
        self.snapshot(frame,binding,read,ty)
    }

    /// Copy aliases refer to the same immutable input axis. Cache each
    /// initializer, not each read, so long shared copy chains stay linear.
    fn formal_or_alias(&mut self, frame: Frame<'a>, at: OccurrenceOrdinal) -> Option<usize> {
        if let Some(formal) = frame.formal(at) { return Some(formal); }
        if !frame.stable_locals { return None; }
        let ty = frame.body.structure.checked_types.expressions.get(&at)?;
        let mut pending = Vec::new();
        let mut read = at;
        let formal = loop {
            if let Some(formal) = frame.formal(read) { break Some(formal); }
            let Some(definition) = self.snapshot_expression(frame,read,ty) else { break None; };
            if let Some(known) = self.bindings(frame)?.aliases.get(&definition) { break *known; }
            pending.push(definition);
            read = definition;
        };
        if !pending.is_empty() {
            let aliases = &mut self.bindings(frame)?.aliases;
            aliases.extend(pending.into_iter().map(|definition| (definition,formal)));
        }
        formal
    }

    fn frame_without_formal_mutation(&mut self,target: PreparedCallable) -> Option<Frame<'a>> {
        let body = self.calls.function_body(target.0,target.1,None)?;
        let ids = body.boundary.checker_parameter_bindings.as_deref()?;
        if ids.len() != body.boundary.parameters.len() || body.contextual_formal().is_some()
            || !body.arms.is_empty() { return None; }
        let frame = Frame { body,target,ids,arrival:false,stable_locals:true };
        self.bindings(frame)?.stable_formals.then_some(frame)
    }

    fn frame(&self, target: PreparedCallable) -> Option<Frame<'a>> {
        let function = self.calls.function_body(target.0, target.1, None)?;
        if function.contextual_formal().is_some() || !function.arms.is_empty() || !function.assignments.is_empty()
            || !function.callable_escapes.is_empty() || !function.allocation_length_calls.is_empty()
            || !function.structure.module_storage_uses.is_empty()
            || !function.structure.checker_directives.is_empty()
            || function.structure.blocks.iter().any(|block| block.unsafe_context)
        { return None; }
        let ids = function.boundary.checker_parameter_bindings.as_deref()?;
        if ids.len() != function.boundary.parameters.len() { return None; }
        Some(Frame { body: function, target, ids, arrival:false,stable_locals:true })
    }

    fn min_max(&mut self, frame: Frame<'a>, condition: OccurrenceOrdinal, yes: OccurrenceOrdinal, no: OccurrenceOrdinal,
        input: &Inputs) -> Option<Envelope> {
        // Recognize the source relation, not a helper's spelling.
        let (left,op,right) = frame.body.structure.prepared_range_binary.get(&condition)?;
        let (lhs,rhs,success,failure) = (self.formal_or_alias(frame,*left)?,self.formal_or_alias(frame,*right)?,
            self.formal_or_alias(frame,yes)?,self.formal_or_alias(frame,no)?);
        let picks_left_on_true = (success,failure) == (lhs,rhs);
        let picks_right_on_true = (success,failure) == (rhs,lhs);
        if !picks_left_on_true && !picks_right_on_true { return None; }
        use super::super::BinaryOperator::*;
        let max = match op {
            Less | LessEqual => picks_right_on_true,
            Greater | GreaterEqual => picks_left_on_true,
            _ => return None,
        };
        let (l,r) = (input.get(lhs)?.as_ref()?,input.get(rhs)?.as_ref()?);
        let pick = if max { std::cmp::max } else { std::cmp::min };
        Some(Envelope { low: pick(l.low.clone(),r.low.clone()), high: pick(l.high.clone(),r.high.clone()) })
    }

    fn facts(&mut self, frame: &Frame<'a>, site: OccurrenceOrdinal, want: bool, input: Inputs) -> Option<Option<Inputs>> {
        self.evaluate(*frame,site,Need::Bool(want),Rc::new(input.into()))?.lanes()
            .map(|row| row.map(|row|Rc::unwrap_or_clone(row).formals))
    }

    fn snapshot_key(frame: Frame<'a>, source: OccurrenceOrdinal, need: Need, inputs: &Rc<RangeRow>) -> SnapshotKey {
        ((frame.target, Rc::clone(inputs), frame.arrival), source, need)
    }

    fn evaluate_snapshot(&mut self, frame: Frame<'a>, source: OccurrenceOrdinal, need: Need, inputs: Rc<RangeRow>) -> Option<Answer> {
        if matches!(need, Need::Int) {
            if let Some(bound)=inputs.snapshots.get(&source.0) {
                return Some(Answer::Int(Some(bound.clone())));
            }
        }
        let key = Self::snapshot_key(frame,source,need,&inputs);
        if let Some(answer) = self.snapshots.get(&key) { return Some(answer.clone()); }
        let answer = self.evaluate(frame,source,need,inputs)?;
        self.snapshots.insert(key,answer.clone());
        Some(answer)
    }

    fn evaluate(&mut self, root: Frame<'a>, at: OccurrenceOrdinal, need: Need, inputs: Rc<RangeRow>) -> Option<Answer> {
        #[derive(Clone, Copy)]
        enum Argument {
            Integer(OccurrenceOrdinal),
            BooleanAxis(usize),
            BooleanLiteral(bool),
            UnknownBoolean,
        }
        enum Step<'a> {
            Visit(Frame<'a>,OccurrenceOrdinal,Need,Rc<RangeRow>),
            Restrict(Frame<'a>,OccurrenceOrdinal,Need),
            Join(Need,&'a ScalarType),
            Arithmetic(&'a BinaryOperator,&'a ScalarType),
            IntegerConversion(Frame<'a>, OccurrenceOrdinal, &'a ScalarType, &'a ScalarType),
            Compare(Frame<'a>,OccurrenceOrdinal,OccurrenceOrdinal,&'a BinaryOperator,bool,Rc<RangeRow>),
            Args(PreparedCallable,Vec<Argument>,Frame<'a>,Need,Rc<RangeRow>,&'a ScalarType),
            Record(Key,Need),
            RecordSnapshot(SnapshotKey),
            Forward(Vec<Argument>,Frame<'a>,Rc<RangeRow>),
        }
        use Answer::{Bool, Int};
        use Step::*;
        let mut steps = vec![Visit(root,at,need,inputs)];
        let mut values = Vec::<Answer>::new();
        let mut active = HashSet::from([root.target]);
        while let Some(step) = steps.pop() {
            #[cfg(test)]
            {
                self.work[0] += 1;
                self.work[2] = self.work[2].max(steps.len()+1);
            }
            match step {
                Visit(frame,e,needed,input) => {
                    let st = &frame.body.structure;
                    let ty = st.checked_types.expressions.get(&e)?;
                    match needed {
                        Need::Int => {
                            if !is_integer_type(ty) { return None; }
                            if let Some(value) = st.prepared_range_literals.get(&e) {
                                if !integer_literal_fits_type(value,ty) { return None; }
                                values.push(Int(Some(Envelope::exact(value.clone()))));
                                continue;
                            }
                            if let Some(i) = frame.formal(e) {
                                values.push(Int(Some(input.get(i)?.clone()?)));
                                continue;
                            }
                            if let Some((left,op,right)) = st.prepared_range_binary.get(&e) {
                                steps.extend([Arithmetic(op,ty),Visit(frame,*right,Need::Int,Rc::clone(&input)),
                                    Visit(frame,*left,Need::Int,input)]);
                                continue;
                            }
                        }
                        Need::Bool(want) => {
                            if *ty != ScalarType::Bool { return None; }
                            if let Some(value) = st.observed_bool_literals.get(&e) {
                                values.push(Bool((want == *value).then_some(input)));
                                continue;
                            }
                            if let Some(axis) = frame.formal(e) {
                                if frame.arrival && !frame.stable_locals {
                                    values.push(Bool(Some(input)));
                                    continue;
                                }
                                let bit = BigInt::from(u8::from(want));
                                let bound = input.get(axis)?;
                                let admits = bound.as_ref().is_none_or(|bound| bound.low <= bit && bit <= bound.high);
                                if !admits {
                                    values.push(Bool(None));
                                } else if bound.as_ref().is_some_and(|bound| bound.low == bound.high) {
                                    values.push(Bool(Some(input)));
                                } else {
                                    let mut input = input;
                                    Rc::make_mut(&mut input)[axis] = Some(Envelope::exact(bit));
                                    values.push(Bool(Some(input)));
                                }
                                continue;
                            }
                            if let Some(inner) = st.observed_bool_negations.get(&e) {
                                steps.push(Visit(frame,*inner,Need::Bool(!want),input));
                                continue;
                            }
                            if let Some(branch) = frame.body.short_circuits.get(&e) {
                                let live = branch.evaluate_right_when;
                                if want != live {
                                    steps.extend([Join(needed,ty),Visit(frame,branch.left,Need::Bool(!live),Rc::clone(&input))]);
                                }
                                steps.extend([Restrict(frame,branch.right,needed),Visit(frame,branch.left,Need::Bool(live),input)]);
                                continue;
                            }
                            if let Some((left,op,right)) = st.prepared_range_binary.get(&e) {
                                steps.extend([Compare(frame,*left,*right,op,want,Rc::clone(&input)),
                                    Visit(frame,*right,Need::Int,Rc::clone(&input)),Visit(frame,*left,Need::Int,input)]);
                                continue;
                            }
                        }
                    }
                    if let Some(snapshot) = self.snapshot_expression(frame,e,ty) {
                        let key = Self::snapshot_key(frame,snapshot,needed,&input);
                        if matches!(needed, Need::Int) {
                            if let Some(bound) = input.snapshots.get(&snapshot.0) {
                                values.push(Int(Some(bound.clone())));
                                continue;
                            }
                        }
                        if let Some(known) = self.snapshots.get(&key) {
                            #[cfg(test)] { self.work[1] += 1; }
                            values.push(known.clone());
                        } else {
                            steps.extend([RecordSnapshot(key),Visit(frame,snapshot,needed,input)]);
                        }
                        continue;
                    }
                    if let Some((condition,yes,no)) = frame.conditional(e) {
                        if matches!(needed, Need::Int) {
                            if let Some(bound) = self.min_max(frame,condition,yes,no,&input) {
                                values.push(Int(Some(bound)));
                                continue;
                            }
                        }
                        steps.extend([Join(needed,ty),Restrict(frame,no,needed),Visit(frame,condition,Need::Bool(false),Rc::clone(&input)),
                            Restrict(frame,yes,needed),Visit(frame,condition,Need::Bool(true),input)]);
                        continue;
                    }
                    if matches!(needed, Need::Int) {
                        if let Some((operand, source)) =
                            super::super::checker_flow::exact_numeric_conversion(frame.body, e)
                        {
                            steps.extend([IntegerConversion(frame,e,source,ty),Visit(frame,operand,Need::Int,input)]);
                            continue;
                        }
                    }
                    let child = frame.body.checked_call_signatures.get(&e).and_then(|signature| {
                        let target = super::authenticate_prepared_direct_edge(self.project,self.calls,frame.target.0,frame.body,e,signature)?;
                        Some((target,signature))
                    });
                    let Some((child,signature)) = child else {
                        // Unknown typed values are an unconstrained range *on
                        // arrival*. This is not a claim that a producing
                        // expression executes, is pure, or returns normally.
                        if frame.arrival && matches!(needed, Need::Int) {
                            values.push(Int(Some(Envelope::whole(ty)?)));
                            continue;
                        }
                        return None;
                    };
                    let mut slots = Vec::with_capacity(signature.parameters.len());
                    for (slot,ty) in signature.parameters.iter().enumerate() {
                        let OccurrenceNode::Expression(argument) = st.edges.get(&(
                            OccurrenceParent::Expression(e),OccurrenceEdge::CallArgument(slot)
                        ))? else { return None; };
                        if st.checked_types.expressions.get(argument)? != ty { return None; }
                        let slot = if is_integer_type(ty) { Argument::Integer(*argument) }
                        else if *ty == ScalarType::Bool {
                            if let Some(value) = st.observed_bool_literals.get(argument) {
                                Argument::BooleanLiteral(*value)
                            } else if frame.stable_locals || !frame.arrival {
                                match self.formal_or_alias(frame,*argument) {
                                    Some(axis) => Argument::BooleanAxis(axis),
                                    None if frame.arrival => Argument::UnknownBoolean,
                                    None => return None,
                                }
                            } else if frame.arrival {
                                // No by-value claim about a mutable caller.
                                Argument::UnknownBoolean
                            } else { return None; }
                        } else { return None; };
                        slots.push(slot);
                    }
                    steps.push(Args(child,slots.clone(),frame,needed,Rc::clone(&input),ty));
                    steps.extend(slots.into_iter().rev().filter_map(|slot| match slot {
                        Argument::Integer(arg) => Some(Visit(frame,arg,Need::Int,Rc::clone(&input))),
                        _ => None,
                    }));
                }
                Restrict(frame,next,need) => {
                    match values.pop()?.lanes()? {
                        Some(row) => steps.push(Visit(frame,next,need,row)),
                        None => values.push(match need { Need::Int => Int(None), Need::Bool(_) => Bool(None) }),
                    }
                }
                Join(need,ty) => {
                    let (r,l) = (values.pop()?,values.pop()?);
                    values.push(match (need,l,r) {
                        (Need::Int,Int(Some(l)),Int(Some(r))) => Int(Some(l.hull(r))),
                        (Need::Int,Int(l),Int(r)) => Int(l.or(r).or_else(|| Envelope::whole(ty))),
                        (Need::Bool(_),Bool(l),Bool(r)) => Bool(join(l,r)),
                        _ => return None,
                    });
                }
                Arithmetic(op,ty) => {
                    let (r,l) = (values.pop()?.bound()?,values.pop()?.bound()?);
                    values.push(Int(Some(l.binary(op,r,ty)?)));
                }
                IntegerConversion(frame, site, source, target) => {
                    let input = values.pop()?.bound()?;
                    let convert = |value| {
                        let (actual, result) = super::super::checker_flow::apply_exact_integer_conversion(
                            frame.body, site, source, value)?;
                        (&actual == target).then_some(result)
                    };
                    let entire = Envelope::whole(target)?;
                    let displacement = &input.high - &input.low;
                    let (low, high) = (convert(input.low)?, convert(input.high)?);
                    // The original exact convert is modular. Endpoints retain
                    // their precision only if the monotone segment did not
                    // cross a representation cut; endpoint order alone is
                    // not enough when an entire wrap fits inside the interval.
                    let bound = if &high - &low == displacement {
                        Envelope { low, high }
                    } else {
                        entire
                    };
                    values.push(Int(Some(bound)));
                }
                Compare(frame,left,right,op,want,mut input) => {
                    let (r,l) = (values.pop()?.bound()?,values.pop()?.bound()?);
                    let relation = IntegerRelation::from_operator(op)?;
                    let relation = if want { relation } else { relation.complement() };
                    if !comparison_possible(&l,&r,relation) {
                        values.push(Bool(None));
                        continue;
                    }
                    let mut viable = true;
                    for (site,own,other,reverse) in [(left,&l,&r,false),(right,&r,&l,true)] {
                        if let Some(axis) = self.formal_or_alias(frame,site) {
                            let bound = Rc::make_mut(&mut input).get_mut(axis)?.as_mut()?;
                            intersect_comparison(bound,op,want,other,reverse)?;
                            viable &= bound.low <= bound.high;
                        } else if let Some(ty)=frame.body.structure.checked_types.expressions.get(&site) {
                            if let Some(origin)=self.snapshot_expression(frame,site,ty) {
                                let bound=Rc::make_mut(&mut input).snapshots.entry(origin.0)
                                    .or_insert_with(||own.clone());
                                intersect_comparison(bound,op,want,other,reverse)?;
                                viable &= bound.low <= bound.high;
                            }
                        }
                    }
                    values.push(Bool(viable.then_some(input)));
                }
                Args(target,slots,frame,needed,outer,ty) => {
                    let mut args = Vec::with_capacity(slots.len());
                    for slot in slots.iter().rev() {
                        let bound = match *slot {
                            Argument::Integer(_) => Some(values.pop()?.bound()?),
                            Argument::BooleanAxis(axis) => outer.get(axis)?.clone(),
                            Argument::BooleanLiteral(value) => Some(Envelope::exact(BigInt::from(u8::from(value)))),
                            Argument::UnknownBoolean => None,
                        };
                        args.push(bound);
                    }
                    args.reverse();
                    let key = (target,Rc::new(args.into()),frame.arrival);
                    if matches!(needed,Need::Bool(_)) { steps.push(Forward(slots,frame,outer)); }
                    let cached = match needed {
                        Need::Int => self.integer.get(&key).cloned(),
                        Need::Bool(want) => self.boolean.get(&(key.clone(),want)).cloned(),
                    };
                    if let Some(known) = cached {
                        #[cfg(test)] { self.work[1] += 1; }
                        values.push(known);
                        continue;
                    }
                    let definition = (!active.contains(&target)).then(|| self.frame(target)).flatten()
                        .and_then(|mut body| {
                            body.arrival=frame.arrival;
                            Some((body,body.returning_output(body.body.structure.root)?))
                        });
                    let Some((definition,output)) = definition else {
                        if frame.arrival && matches!(needed, Need::Int) {
                            values.push(Int(Some(Envelope::whole(ty)?)));
                            continue;
                        }
                        return None;
                    };
                    active.insert(target);
                    let local = Rc::clone(&key.1);
                    steps.extend([Record(key,needed),Visit(definition,output,needed,local)]);
                }
                Record(key,needed) => {
                    active.remove(&key.0);
                    let value = values.last()?.clone();
                    match needed {
                        Need::Int => self.integer.insert(key,value),
                        Need::Bool(want) => self.boolean.insert((key,want),value),
                    };
                }
                RecordSnapshot(key) => {
                    self.snapshots.insert(key,values.last()?.clone());
                }
                Forward(slots,frame,mut outer) => {
                    let narrowed = values.pop()?.lanes()?;
                    let mut viable = narrowed.is_some();
                    if let Some(row) = narrowed {
                        if slots.len() != row.len() { return None; }
                        for (slot,bounds) in slots.into_iter().zip(row.iter()) {
                            let Some(bounds) = bounds else { continue; };
                            let axis = match slot {
                                Argument::Integer(arg) => self.formal_or_alias(frame,arg),
                                Argument::BooleanAxis(axis) => Some(axis),
                                _ => None,
                            };
                            if let Some(axis) = axis {
                                let current = Rc::make_mut(&mut outer).get_mut(axis)?;
                                if let Some(current) = current {
                                    current.low = std::cmp::max(current.low.clone(),bounds.low.clone());
                                    current.high = std::cmp::min(current.high.clone(),bounds.high.clone());
                                    viable &= current.low <= current.high;
                                } else {
                                    *current = Some(bounds.clone());
                                }
                            }
                        }
                    }
                    values.push(Bool(viable.then_some(outer)));
                }
            }
        }
        if values.len() != 1 { return None; }
        values.pop()
    }

    #[cfg(test)]
    pub(super) fn work(&self) -> [usize;3] { self.work }

    fn refine_at_site(&mut self, frame: Frame<'a>, site: OccurrenceOrdinal,
        parents: &HashMap<OccurrenceParent,(OccurrenceParent,OccurrenceEdge)>,
        known: &mut HashMap<OccurrenceParent,Lanes>) -> Option<Lanes> {
        let mut cursor = OccurrenceParent::Expression(site);
        let mut suffix = Vec::new();
        while !known.contains_key(&cursor) {
            let &(parent,edge) = parents.get(&cursor)?;
            suffix.push((cursor,parent,edge));
            cursor = parent;
        }
        let mut current = known.get(&cursor)?.clone();
        for (child,parent,edge) in suffix.into_iter().rev() {
            let mut guard = None;
            if let OccurrenceParent::Expression(at) = parent {
                match edge {
                    OccurrenceEdge::ThenBranch | OccurrenceEdge::ElseBranch => {
                        let condition = match frame.body.conditionals.get(&at)? {
                            ConditionalRegion::Unit { condition, .. } | ConditionalRegion::Value { condition, .. } => *condition,
                        };
                        guard = Some((condition,edge == OccurrenceEdge::ThenBranch));
                    }
                    OccurrenceEdge::BinaryRight => {
                        if let Some(region) = frame.body.short_circuits.get(&at) {
                            guard = Some((region.left,region.evaluate_right_when));
                        }
                    }
                    _ => {}
                }
            }
            if let (Some((guard,want)),Some(row)) = (guard,&current) {
                // An unknown guard does not rule out its arm. Cache the
                // shared unchanged prefix as well as checked refinements.
                if let Some(answer) = self.evaluate(frame,guard,Need::Bool(want),Rc::clone(row)) {
                    current = answer.lanes()?;
                }
            }
            known.insert(child,current.clone());
        }
        Some(current)
    }

    /// Bounds on the arguments of this exact incoming call in a given entry
    /// envelope. This never narrows any other activation of the target.
    fn edge_inputs(&mut self, frame: Frame<'a>, site: OccurrenceOrdinal,
        parents: &HashMap<OccurrenceParent,(OccurrenceParent,OccurrenceEdge)>,
        known: &mut HashMap<OccurrenceParent,Lanes>) -> Option<Option<Inputs>> {
        let Some(row) = self.refine_at_site(frame,site,parents,known)? else { return Some(None); };
        let st = &frame.body.structure;
        let signature = frame.body.checked_call_signatures.get(&site)?;
        let args = signature.parameters.iter().enumerate().map(|(slot,ty)| {
            let OccurrenceNode::Expression(arg) = st.edges.get(&(
                OccurrenceParent::Expression(site),OccurrenceEdge::CallArgument(slot)))? else { return None; };
            if st.checked_types.expressions.get(arg)? != ty { return None; }
            if *ty == ScalarType::Bool { return Some(None); }
            let entire = Envelope::whole(ty)?;
            // A typed value outside this vocabulary is unknown, not a
            // new externally supplied prerequisite.
            Some(Some(self.evaluate(frame,*arg,Need::Int,Rc::clone(&row)).and_then(Answer::bound).unwrap_or(entire)))
        }).collect::<Option<Inputs>>()?;
        Some(Some(args))
    }

    /// All call sites here are prepared identities of this one frame, not
    /// an assertion that all ways to enter its callee have been enumerated.
    pub(super) fn direct_edge_envelopes(
        &mut self, owner: PreparedCallable, callee: PreparedCallable, input: &Inputs,
    ) -> Option<Vec<IncomingRangeEdge>> {
        self.direct_edge_envelopes_with_unknown_places(owner,callee,input,false)
    }

    /// Ranges for independently initialized typed formals on paths to
    /// the actual expressions. Structural parents and a refined branch
    /// prefix are shared across demands from this activation.
    pub(super) fn integer_axes_at_expressions(
        &mut self,target:PreparedCallable,sites:&[(OccurrenceOrdinal,usize)],
        parents:&HashMap<OccurrenceParent,(OccurrenceParent,OccurrenceEdge)>,
    )->Option<Vec<Option<Envelope>>> {
        let mut frame=self.frame_without_formal_mutation(target)?;
        frame.arrival=true;
        let initial=initial_requirement_inputs(frame.body)?;
        for (_,axis) in sites { initial.get(*axis)?.as_ref()?; }
        let mut known=HashMap::from([(
            OccurrenceParent::Block(frame.body.structure.root),Some(Rc::new(initial.into())))]);
        sites.iter().map(|(site,axis)| match self.refine_at_site(frame,*site,parents,&mut known)? {
            Some(row)=>Some(Some(row.get(*axis)?.as_ref()?.clone())),
            None=>Some(None),
        }).collect()
    }

    pub(super) fn all_symbolic_arrival_integer_axes(
        &mut self,caller:PreparedCallable,callee:PreparedCallable,axes:&[usize],
    )->Option<Vec<ProjectedIncomingIntegers>> {
        let body=self.calls.function_body(caller.0,caller.1,None)?;
        self.arrival_integer_projection(caller,callee,&initial_inputs(body)?,axes)
    }

    #[cfg(test)]
    pub(super) fn forward_arrival_integer_axes(
        &mut self,incoming:&IncomingRangeEdge,callee:PreparedCallable,axes:&[usize],
    )->Option<Vec<ProjectedIncomingIntegers>> {
        self.arrival_integer_projection(incoming.callee,callee,incoming.inputs.as_ref()?,axes)
    }

    fn arrival_integer_projection(
        &mut self,caller:PreparedCallable,callee:PreparedCallable,input:&Inputs,axes:&[usize],
    )->Option<Vec<ProjectedIncomingIntegers>> {
        let mut frame=self.frame_without_formal_mutation(caller)?;
        frame.arrival=true;
        if !contained(&initial_inputs(frame.body)?,input){return None;}
        let parents=occurrence_parents(frame.body)?;
        let structure=&frame.body.structure;
        let mut known=HashMap::from([(
            OccurrenceParent::Block(structure.root),Some(Rc::new(input.clone().into())))]);
        let mut edges=Vec::new();
        for at in &frame.body.call_occurrences {
            let site=at.ordinal;
            if structure.checker_direct_targets.get(&site)!=Some(&callee){continue;}
            let signature=frame.body.checked_call_signatures.get(&site)?;
            if super::authenticate_prepared_direct_edge(self.project,self.calls,caller.0,frame.body,site,signature)?!=callee{
                return None;
            }
            let operands=axes.iter().map(|index|{
                let ty=signature.parameters.get(*index)?;
                let whole=Envelope::whole(ty)?;
                let OccurrenceNode::Expression(operand)=*structure.edges.get(&(
                    OccurrenceParent::Expression(site),OccurrenceEdge::CallArgument(*index)))? else {return None;};
                (structure.checked_types.expressions.get(&operand)==Some(ty)).then_some((operand,whole))
            }).collect::<Option<Vec<_>>>()?;
            let ranges=self.refine_at_site(frame,site,&parents,&mut known)?.map(|row|{
                operands.into_iter().map(|(operand,whole)|
                    self.evaluate(frame,operand,Need::Int,Rc::clone(&row))
                        .and_then(Answer::bound).unwrap_or(whole)
                ).collect()
            });
            edges.push(ProjectedIncomingIntegers {site,ranges});
        }
        (!edges.is_empty()).then_some(edges)
    }

    #[cfg(test)]
    pub(super) fn all_symbolic_arrival_edges(
        &mut self,caller:PreparedCallable,callee:PreparedCallable,
    )->Option<Vec<IncomingRangeEdge>> {
        let body=self.calls.function_body(caller.0,caller.1,None)?;
        self.direct_arrival_edge_envelopes(caller,callee,&initial_inputs(body)?)
    }

    pub(super) fn direct_arrival_edge_envelopes(
        &mut self, owner: PreparedCallable, callee: PreparedCallable, input: &Inputs,
    ) -> Option<Vec<IncomingRangeEdge>> {
        self.direct_edge_envelopes_with_unknown_places(owner,callee,input,true)
    }

    fn direct_edge_envelopes_with_unknown_places(
        &mut self, owner: PreparedCallable, callee: PreparedCallable, input: &Inputs, arrival: bool,
    ) -> Option<Vec<IncomingRangeEdge>> {
        let mut frame = self.frame_without_formal_mutation(owner)?;
        frame.arrival = arrival;
        if !contained(&initial_inputs(frame.body)?,input) { return None; }
        let parents = occurrence_parents(frame.body)?;
        let mut known = HashMap::from([(OccurrenceParent::Block(frame.body.structure.root),Some(Rc::new(input.clone().into())))]);
        let mut edges = Vec::new();
        for site in &frame.body.call_occurrences {
            if frame.body.structure.checker_direct_targets.get(&site.ordinal) != Some(&callee) { continue; }
            let sig = frame.body.checked_call_signatures.get(&site.ordinal)?;
            if super::authenticate_prepared_direct_edge(self.project,self.calls,owner.0,frame.body,site.ordinal,sig)? != callee { return None; }
            edges.push(IncomingRangeEdge { caller:owner, callee, site:site.ordinal,
                inputs:self.edge_inputs(frame,site.ordinal,&parents,&mut known)? });
        }
        (!edges.is_empty()).then_some(edges)
    }

    /// Exact monotone self-edge checking after initial rows are proved by
    /// their incoming caller; the default top external row does not
    /// silently borrow that caller's bound.
    pub(super) fn guarded_self_induction(
        &mut self, target: PreparedCallable, invariant: &Inputs, initial: &IncomingRangeEdge,
    ) -> Option<Vec<OccurrenceOrdinal>> {
        if initial.callee != target || initial.caller == target || !contained(invariant,initial.inputs.as_ref()?) { return None; }
        let mut returned = Vec::new();
        for next in self.direct_edge_envelopes(target,target,invariant)? {
            if next.inputs.as_ref().is_some_and(|row| !contained(invariant,row)) { return None; }
            returned.push(next.site);
        }
        Some(returned)
    }

    /// Close only obligations universal under exact same-call branch facts.
    /// Every remaining authored site and any unsupported history use the
    /// existing search; proving one call site never certifies other callers.
    pub(super) fn close_guarded_formals(&mut self, target: PreparedCallable) -> Option<Vec<ByteSpan>> {
        let body = self.calls.function_body(target.0,target.1,None)?;
        // This certificate covers only the predicate at its source point.
        // It neither summarizes the return nor supplies a value to callers.
        self.requirements_in_envelope(target,initial_requirement_inputs(body)?)
    }

    fn requirements_in_envelope(&mut self, target: PreparedCallable, entry: Inputs) -> Option<Vec<ByteSpan>> {
        let b = self.calls.function_body(target.0,target.1,None)?;
        let st = &b.structure;
        // A predicate may already follow from the entire typed entry
        // range. Absence of an enclosing branch is not a missing fact.
        if st.checker_directives.is_empty()
            || !contained(&initial_requirement_inputs(b)?,&entry)
            || b.boundary.parameters.iter().zip(&entry).any(|(p,x)|
                matches!(p.ty,ScalarType::F32 | ScalarType::F64) && x.is_some())
        { return None; }
        let frame = self.frame_without_formal_mutation(target)?;
        let parents = occurrence_parents(frame.body)?;
        let mut known = HashMap::from([(OccurrenceParent::Block(st.root),Some(Rc::new(entry.into())))]);
        let mut covered = Vec::new();
        for (&expression,directive) in &st.checker_directives {
            if directive.operation != CheckerOperation::Require { return None; }
            let inputs = self.refine_at_site(frame,expression,&parents,&mut known)??;
            self.requirement_accepts(frame,expression,Rc::clone(&inputs))
                .or_else(||self.relational_requirement(frame,expression,&parents,&inputs))
                .or_else(||self.same_axis_arithmetic_requirement(frame,expression,&inputs))
                .or_else(||self.correlated_arithmetic_requirement(frame,expression,&inputs))?;
            covered.push(b.occurrences.get(expression.0)?.span);
        }
        Some(covered)
    }

    /// Exact difference bounds for guards shared by an authenticated
    /// activation. Unlike materialized branch splitting this retains
    /// the relation among all values in the same state.
    fn relational_requirement(
        &mut self,frame:Frame<'a>,site:OccurrenceOrdinal,
        parents:&HashMap<OccurrenceParent,(OccurrenceParent,OccurrenceEdge)>,
        input:&Rc<RangeRow>,
    )->Option<()> {
        let b=frame.body;
        let st=&b.structure;
        let directive=st.checker_directives.get(&site)?;
        let OccurrenceNode::Expression(condition)=*st.edges.get(&(
            OccurrenceParent::Expression(site),OccurrenceEdge::CallArgument(0)))? else {return None;};
        if st.checked_types.expressions.get(&condition)!=Some(&ScalarType::Bool)
            || b.occurrences.get(condition.0)?.span!=directive.condition {return None;}
        let mut graph=DifferenceBounds::default();
        let mut cursor=OccurrenceParent::Expression(site);
        let mut pending=Vec::new();
        while let Some(&(parent,edge))=parents.get(&cursor){
            if let OccurrenceParent::Expression(at)=parent {
                match edge {
                    OccurrenceEdge::ThenBranch | OccurrenceEdge::ElseBranch=>{
                        let (ConditionalRegion::Unit{condition,..}|ConditionalRegion::Value{condition,..})=
                            b.conditionals.get(&at)?;
                        pending.push((*condition,edge==OccurrenceEdge::ThenBranch));
                    }
                    OccurrenceEdge::BinaryRight=>{
                        if let Some(cut)=b.short_circuits.get(&at) {
                            pending.push((cut.left,cut.evaluate_right_when));
                        }
                    }
                    _=>{}
                }
            }
            cursor=parent;
        }
        while let Some((at,want))=pending.pop(){
            if let Some(operand)=st.observed_bool_negations.get(&at){
                pending.push((*operand,!want));
                continue;
            }
            if let Some(cut)=b.short_circuits.get(&at) {
                if cut.join==at && cut.evaluate_right_when==want && cut.bypass!=want {
                    pending.extend([(cut.right,want),(cut.left,want)]);
                }
                continue;
            }
            let Some((left,op,right))=st.prepared_range_binary.get(&at) else {continue;};
            let Some(relation)=IntegerRelation::from_operator(op) else {continue;};
            let Some((left,right))=self.difference_pair(frame,*left,*right,None,input) else {continue;};
            for axis in [left.axis,right.axis].into_iter().flatten() {
                graph.bound(axis,input.get(axis)?.as_ref()?);
            }
            graph.assume(&left,&right,if want{relation}else{relation.complement()});
        }
        if graph.constraints.is_empty(){return None;}
        let mut goal=vec![condition];
        let mut pairs=Vec::new();
        while let Some(at)=goal.pop(){
            if let Some(cut)=b.short_circuits.get(&at) {
                if cut.join!=at || !cut.evaluate_right_when || cut.bypass{return None;}
                goal.extend([cut.right,cut.left]);
                continue;
            }
            let (left,op,right)=st.prepared_range_binary.get(&at)?;
            let relation=IntegerRelation::from_operator(op)?;
            let (left,right)=self.difference_pair(frame,*left,*right,Some(&mut graph),input)?;
            pairs.push((left,right,relation));
        }
        (!pairs.is_empty()&&pairs.iter().all(|(a,b,relation)|graph.proves(a,b,*relation))).then_some(())
    }

    /// Normalize only same-width integer formals, checked constants,
    /// and immutable locals built by typed additions/subtractions that
    /// are representable on every reaching state. Do not substitute
    /// an arithmetic source when it may have wrapped.
    fn difference_pair(
        &mut self,frame:Frame<'a>,left:OccurrenceOrdinal,right:OccurrenceOrdinal,
        mut graph:Option<&mut DifferenceBounds>,input:&Rc<RangeRow>,
    )->Option<(DifferenceTerm,DifferenceTerm)> {
        let st=&frame.body.structure;
        let ty=st.checked_types.expressions.get(&left)?;
        if st.checked_types.expressions.get(&right)!=Some(ty){return None;}
        let full=Envelope::whole(ty)?;
        let mut normalize=|mut at:OccurrenceOrdinal,mut graph:Option<&mut DifferenceBounds>| {
            let mut adjustments=Vec::new();
            let mut visited=HashSet::new();
            let mut result=loop{
                if !visited.insert(at) || st.checked_types.expressions.get(&at)!=Some(ty){return None;}
                if let Some(value)=st.prepared_range_literals.get(&at) {
                    if value<&full.low || value>&full.high{return None;}
                    break DifferenceTerm{axis:None,offset:value.clone()};
                }
                if let Some(PlainNameIdentity::Lexical(id))=frame.body.prepared_plain_name(at){
                    if let Some(axis)=frame.ids.iter().position(|formal|formal==id) {
                        if &frame.body.boundary.parameters.get(axis)?.ty!=ty{return None;}
                        if let Some(g)=graph.as_deref_mut(){g.bound(axis,input.get(axis)?.as_ref()?);}
                        break DifferenceTerm{axis:Some(axis),offset:BigInt::from(0)};
                    }
                    // When building branch constraints use raw formals
                    // only; an opaque local may have needed that guard.
                    if graph.is_none(){return None;}
                    at=self.snapshot(frame,id,at,ty)?;
                    continue;
                }
                graph.as_ref()?;
                let (lhs,op,rhs)=st.prepared_range_binary.get(&at)?;
                if st.checked_types.expressions.get(lhs)!=Some(ty)
                    || st.checked_types.expressions.get(rhs)!=Some(ty) {return None;}
                let adjust=match op {
                    BinaryOperator::Add=>if let Some(constant)=st.prepared_range_literals.get(rhs){
                        (*lhs,constant.clone())
                    }else{(*rhs,st.prepared_range_literals.get(lhs)?.clone())},
                    BinaryOperator::Subtract=>(*lhs,-st.prepared_range_literals.get(rhs)?),
                    _=>return None,
                };
                adjustments.push(adjust.1);
                at=adjust.0;
            };
            for adjustment in adjustments.into_iter().rev(){
                result.offset+=adjustment;
                if let Some(g)=graph.as_deref_mut(){
                    if !g.represents(&result,&full){return None;}
                }
            }
            Some(result)
        };
        let left=normalize(left,graph.as_deref_mut())?;
        let right=normalize(right,graph)?;
        Some((left,right))
    }

    fn typed_correlated_arithmetic(&mut self, frame: Frame<'a>, site: OccurrenceOrdinal, ty: &ScalarType, input: &RangeRow,
        cache: &mut HashMap<OccurrenceOrdinal, GuardedIntegerTerm>) -> Option<GuardedIntegerTerm> {
        enum Task { Visit(OccurrenceOrdinal), Alias(OccurrenceOrdinal,OccurrenceOrdinal), Binary(OccurrenceOrdinal) }
        let st = &frame.body.structure;
        let whole = Envelope::whole(ty)?;
        let mut pending = vec![Task::Visit(site)];
        while let Some(task) = pending.pop() {
            let (at, term) = match task {
                Task::Visit(at) => {
                    if cache.contains_key(&at) { continue; }
                    if st.checked_types.expressions.get(&at) != Some(ty) { return None; }
                    if let Some(axis) = frame.formal(at) {
                        if &frame.body.boundary.parameters.get(axis)?.ty != ty { return None; }
                        (at, GuardedIntegerTerm::formal(axis))
                    } else if let Some(value) = st.prepared_range_literals.get(&at) {
                        if !super::super::typecheck::integer_literal_fits_type(value, ty) { return None; }
                        (at, GuardedIntegerTerm::literal(value.clone()))
                    } else if let Some(init) = self.snapshot_expression(frame, at, ty) {
                        pending.extend([Task::Alias(at, init), Task::Visit(init)]); continue;
                    } else {
                        let (left,op,right) = st.prepared_range_binary.get(&at)?;
                        if !matches!(op, BinaryOperator::Add | BinaryOperator::Subtract | BinaryOperator::Multiply | BinaryOperator::Divide | BinaryOperator::Remainder) { return None; }
                        pending.extend([Task::Binary(at), Task::Visit(*right), Task::Visit(*left)]); continue;
                    }
                }
                Task::Alias(at,init) => (at, cache.get(&init)?.clone()),
                Task::Binary(at) => {
                    let (left,op,right) = st.prepared_range_binary.get(&at)?;
                    let lhs=cache.get(left)?;
                    let rhs=cache.get(right)?;
                    let term=if matches!(op,BinaryOperator::Divide|BinaryOperator::Remainder) {
                        lhs.checked_fixed_radix(op,rhs,ty,input)?
                    } else { lhs.combine(op,rhs)? };
                    (at,term)
                }
            };
            // Check every original typed operation, not just the reduced comparison.
            let bounds = term.bounds(input)?;
            if bounds.low < whole.low || bounds.high > whole.high { return None; }
            cache.insert(at, if bounds.low == bounds.high { GuardedIntegerTerm::literal(bounds.low) } else { term });
        }
        cache.get(&site).cloned()
    }

    fn correlated_arithmetic_requirement(&mut self, frame: Frame<'a>, site: OccurrenceOrdinal, input: &RangeRow) -> Option<()> {
        let body = frame.body;
        let st = &body.structure;
        let directive = st.checker_directives.get(&site)?;
        let OccurrenceNode::Expression(condition) = *st.edges.get(&(OccurrenceParent::Expression(site),OccurrenceEdge::CallArgument(0)))? else { return None; };
        if st.checked_types.expressions.get(&condition) != Some(&ScalarType::Bool) || body.occurrences.get(condition.0)?.span != directive.condition { return None; }
        let mut pending = vec![condition];
        let mut cache = HashMap::new();
        while let Some(at) = pending.pop() {
            if let Some(cut) = body.short_circuits.get(&at) {
                if cut.join != at || !cut.evaluate_right_when || cut.bypass { return None; }
                pending.extend([cut.right,cut.left]); continue;
            }
            let (left,op,right) = st.prepared_range_binary.get(&at)?;
            let relation = IntegerRelation::from_operator(op)?;
            let ty = st.checked_types.expressions.get(left)?;
            if !is_integer_type(ty) || st.checked_types.expressions.get(right) != Some(ty) { return None; }
            let lhs = self.typed_correlated_arithmetic(frame,*left,ty,input,&mut cache)?;
            let rhs = self.typed_correlated_arithmetic(frame,*right,ty,input,&mut cache)?;
            let bounds = lhs.combine(&BinaryOperator::Subtract,&rhs)?.bounds(input)?;
            if !relation.accepts_closed(&bounds.low,&bounds.high,&BigInt::default()) { return None; }
        }
        Some(())
    }

    /// Validate exact endpoint extrema of f(x)-x without expanding the domain.
    fn same_axis_arithmetic_requirement(&mut self,frame:Frame<'a>,site:OccurrenceOrdinal,input:&Rc<RangeRow>,)->Option<()> {
        let b=frame.body;
        let st=&b.structure;
        let directive=st.checker_directives.get(&site)?;
        let OccurrenceNode::Expression(condition)=*st.edges.get(&(OccurrenceParent::Expression(site),OccurrenceEdge::CallArgument(0)))? else {return None;};
        if st.checked_types.expressions.get(&condition)!=Some(&ScalarType::Bool) || b.occurrences.get(condition.0)?.span!=directive.condition {return None;}
        let mut goals=vec![condition];
        while let Some(at)=goals.pop(){
            if let Some(cut)=b.short_circuits.get(&at) {
                if cut.join!=at || !cut.evaluate_right_when || cut.bypass{return None;}
                goals.extend([cut.right,cut.left]);
                continue;
            }
            let (left,op,right)=st.prepared_range_binary.get(&at)?;
            let relation=IntegerRelation::from_operator(op)?;
            let ty=st.checked_types.expressions.get(left)?;
            if !is_integer_type(ty)||st.checked_types.expressions.get(right)!=Some(ty){return None;}
            let (computed,axis,relation)=if let Some(axis)=self.formal_or_alias(frame,*right){(*left,axis,relation)}else{(*right,self.formal_or_alias(frame,*left)?,relation.reversed())};
            let mut visited=HashSet::new();
            let mut expression=computed;
            while let Some(initializer)=self.snapshot_expression(frame,expression,ty) {
                if !visited.insert(expression){return None;}
                expression=initializer;
            }
            let (a,operation,b)=st.prepared_range_binary.get(&expression)?;
            if st.checked_types.expressions.get(a)!=Some(ty)||st.checked_types.expressions.get(b)!=Some(ty){return None;}
            let (operand,constant)=match operation {
                BinaryOperator::Multiply=>if let Some(n)=st.prepared_range_literals.get(b){(*a,n)}else{(*b,st.prepared_range_literals.get(a)?)},
                BinaryOperator::Divide|BinaryOperator::Remainder=>(*a,st.prepared_range_literals.get(b)?),
                _=>return None,
            };
            if self.formal_or_alias(frame,operand)!=Some(axis) || &frame.body.boundary.parameters.get(axis)?.ty!=ty {return None;}
            let bounds=input.get(axis)?.as_ref()?;
            let difference=|x:&BigInt| {
                let value=super::super::checker_flow::apply_observed_integer_operator(ty,operation,x.clone(),constant.clone())?;
                Some(value-x)
            };
            let first=difference(&bounds.low)?;
            let last=difference(&bounds.high)?;
            // f(x)-x is linear for a checked constant product. Quotient-minus-x
            // is nonincreasing for a fixed nonzero divisor; remainder-minus-x
            // is -(x/divisor)*divisor. MIN/-1 is at the checked low endpoint.
            let (smallest,largest)=if first<=last{(first,last)}else{(last,first)};
            if !relation.accepts_closed(&smallest,&largest,&BigInt::from(0)){return None;}
        }
        Some(())
    }

    fn requirement_accepts(&mut self, frame: Frame<'a>, site: OccurrenceOrdinal, input: Rc<RangeRow>) -> Option<()> {
        use crate::scalar::reference::CheckerOrdinaryBoolean;
        let b = frame.body;
        let st = &b.structure;
        let directive = st.checker_directives.get(&site)?;
        if directive.operation != CheckerOperation::Require { return None; }
        match directive.predicate.as_ref() {
            Some(CheckerPredicate::Boolean(value)) => value.then_some(()),
            Some(CheckerPredicate::Integer(c)) => self.integer_requirement_accepts(frame,site,c,&input),
            None => {
                // Keep the prior interval fast path for simple integer
                // conjunctions. Other shapes use the same typed evaluator
                // used for guards, instead of reinterpreting the proof AST.
                if let Some(predicate) = st.checker_ordinary_booleans.get(&site) {
                    let mut todo = vec![predicate];
                    loop {
                        match todo.pop() {
                            Some(CheckerOrdinaryBoolean::Integer(c)) => self.integer_requirement_accepts(frame,site,c,&input)?,
                            Some(CheckerOrdinaryBoolean::And(pair)) => todo.extend(pair.iter().rev()),
                            None => return Some(()),
                            _ => break,
                        }
                    }
                }
                let OccurrenceNode::Expression(condition) = st.edges.get(&(
                    OccurrenceParent::Expression(site), OccurrenceEdge::CallArgument(0),
                ))? else { return None; };
                if st.checked_types.expressions.get(condition) != Some(&ScalarType::Bool)
                    || b.occurrences.get(condition.0)?.span != directive.condition
                { return None; }
                matches!(self.evaluate(frame,*condition,Need::Bool(false),input),
                    Some(Answer::Bool(None))).then_some(())
            }
            _ => None,
        }
    }

    fn integer_requirement_accepts(
        &mut self, frame: Frame<'a>, site: OccurrenceOrdinal, predicate: &super::super::checker_flow::IntegerPredicate,
        input: &Rc<RangeRow>,
    ) -> Option<()> {
        let relation = IntegerRelation::from_operator(&predicate.operator)?;
        if let Some(axis) = frame.ids.iter().position(|id| id == &predicate.binding) {
            let range = input.get(axis)?.as_ref()?;
            if frame.body.boundary.parameters.get(axis)?.ty != predicate.ty { return None; }
            return relation.accepts_closed(&range.low,&range.high,&predicate.bound).then_some(());
        }
        let snapshot = self.snapshot(frame,&predicate.binding,site,&predicate.ty)?;
        let range = self.evaluate_snapshot(frame,snapshot,Need::Int,Rc::clone(input))?.bound()?;
        relation.accepts_closed(&range.low,&range.high,&predicate.bound).then_some(())
    }

    /// An exact literal edge does not depend on caller storage, preceding
    /// host calls, or the guard leading to it. It is conditional on the actual
    /// call being reached and says nothing about other ways into its callee.
    pub(super) fn literal_call_seeds(&self, caller: PreparedCallable, callee: PreparedCallable) -> Option<Vec<IncomingRangeEdge>> {
        let body = self.calls.function_body(caller.0,caller.1,None)?;
        let st = &body.structure;
        let mut edges = Vec::new();
        for call in &body.call_occurrences {
            let site = call.ordinal;
            if st.checker_direct_targets.get(&site) != Some(&callee) { continue; }
            let sig = body.checked_call_signatures.get(&site)?;
            if super::authenticate_prepared_direct_edge(self.project,self.calls,caller.0,body,site,sig)? != callee { return None; }
            let inputs = sig.parameters.iter().enumerate().map(|(slot,ty)| {
                let OccurrenceNode::Expression(argument) = st.edges.get(&(
                    OccurrenceParent::Expression(site),OccurrenceEdge::CallArgument(slot)))? else { return None; };
                if st.checked_types.expressions.get(argument)? != ty || !is_integer_type(ty) { return None; }
                let value = st.prepared_range_literals.get(argument)?;
                integer_literal_fits_type(value,ty).then(|| Some(Envelope::exact(value.clone())))
            }).collect::<Option<Inputs>>()?;
            edges.push(IncomingRangeEdge { caller,callee,site,inputs:Some(inputs) });
        }
        (!edges.is_empty()).then_some(edges)
    }

    /// Conditional on reaching a prepared occurrence, bound its typed
    /// arguments with no claims about the caller's effects or any branch.
    /// In particular, a local/current module value starts as its full type;
    /// a pure max/min in that argument can still establish an outer bound.
    pub(super) fn unconstrained_arrival_edges(&mut self, caller: PreparedCallable, callee: PreparedCallable)
        -> Option<Vec<IncomingRangeEdge>> {
        let body = self.calls.function_body(caller.0,caller.1,None)?;
        let st = &body.structure;
        let ids = body.boundary.checker_parameter_bindings.as_deref()?;
        if ids.len() != body.boundary.parameters.len() || !body.arms.is_empty() || body.contextual_formal().is_some() {
            return None;
        }
        let input = Rc::new(initial_inputs(body)?.into());
        let frame = Frame { body,target:caller,ids,arrival:true,stable_locals:false };
        let mut edges = Vec::new();
        for call in &body.call_occurrences {
            let site = call.ordinal;
            if st.checker_direct_targets.get(&site) != Some(&callee) { continue; }
            let signature = body.checked_call_signatures.get(&site)?;
            if super::authenticate_prepared_direct_edge(self.project,self.calls,caller.0,body,site,signature)? != callee { return None; }
            let values = signature.parameters.iter().enumerate().map(|(slot,ty)| {
                let OccurrenceNode::Expression(argument) = st.edges.get(&(
                    OccurrenceParent::Expression(site),OccurrenceEdge::CallArgument(slot)))? else { return None; };
                if st.checked_types.expressions.get(argument)? != ty { return None; }
                if *ty == ScalarType::Bool { return Some(None); }
                let value = self.evaluate(frame,*argument,Need::Int,Rc::clone(&input)).and_then(Answer::bound);
                Some(Some(value.unwrap_or(Envelope::whole(ty)?)))
            }).collect::<Option<Inputs>>()?;
            edges.push(IncomingRangeEdge { caller,callee,site,inputs:Some(values) });
        }
        (!edges.is_empty()).then_some(edges)
    }

    /// Ranges on a direct child edge of this activation only. Opaque effects
    /// elsewhere cannot be used to claim no indirect reentry or termination.
    pub(super) fn forward_incoming_edge(&mut self, incoming: &IncomingRangeEdge, callee: PreparedCallable)
        -> Option<Vec<IncomingRangeEdge>> {
        self.direct_edge_envelopes(incoming.callee,callee,incoming.inputs.as_ref()?)
    }

    /// Transport the incoming by-value row to this activation's ordinary
    /// child sites. Reads of unmodeled captured storage use their types,
    /// never startup values; the owner must still have immutable formals.
    /// The result is conditional on arrival, not a history or a return proof.
    pub(super) fn forward_arrival_edge(&mut self, incoming: &IncomingRangeEdge, callee: PreparedCallable)
        -> Option<Vec<IncomingRangeEdge>> {
        // Empty arms were proven unreachable at the preceding site.
        let Some(inputs) = incoming.inputs.as_ref() else { return Some(Vec::new()); };
        self.direct_arrival_edge_envelopes(incoming.callee,callee,inputs)
    }

    /// Induction covers the original self-call edges and derives the child
    /// bound on every direct site in those iterations. No dynamic callback
    /// route or separately seeded activation borrows this result.
    pub(super) fn forward_inductive_edges(&mut self, seed: &IncomingRangeEdge, invariant: &Inputs, callee: PreparedCallable)
        -> Option<(Vec<OccurrenceOrdinal>,Vec<IncomingRangeEdge>)> {
        let steps = self.guarded_self_induction(seed.callee,invariant,seed)?;
        Some((steps,self.direct_edge_envelopes(seed.callee,callee,invariant)?))
    }

    /// Prove only the first directive, before any possible effect. A later
    /// unsafe host call is not used as evidence or covered by this proof.
    pub(super) fn incoming_entry_requirement(&mut self, edge: &IncomingRangeEdge) -> Option<ByteSpan> {
        let body = self.calls.function_body(edge.callee.0,edge.callee.1,None)?;
        let input = edge.inputs.as_ref()?;
        if !body.checker_returns_unit() || !body.arms.is_empty() || body.contextual_formal().is_some()
            || !contained(&initial_inputs(body)?,input) { return None; }
        let ids = body.boundary.checker_parameter_bindings.as_deref()?;
        if ids.len() != body.boundary.parameters.len() { return None; }
        let block = body.structure.blocks.get(body.structure.root.0)?;
        if block.unsafe_context { return None; }
        let BlockItemKind::Evaluation { expression } = block.items.first()?.kind else { return None; };
        self.requirement_accepts(Frame { body,target:edge.callee,ids,arrival:false,stable_locals:false },
            expression,Rc::new(input.clone().into()))?;
        Some(body.occurrences.get(expression.0)?.span)
    }

    /// A returning or nonreturning activation at one specific incoming
    /// source occurrence. This result is not a package entry roster, and
    /// cannot remove ordinary search for different callers.
    pub(super) fn prove_inductive_activation(&mut self, initial: &IncomingRangeEdge,
        invariant: &Inputs) -> Option<(Vec<OccurrenceOrdinal>, Vec<ByteSpan>)> {
        let target = initial.callee;
        self.verify_no_indirect_reentry(target)?;
        let steps = self.guarded_self_induction(target,invariant,initial)?;
        let requirements = self.requirements_in_envelope(target,invariant.clone())?;
        Some((steps,requirements))
    }

    fn verify_no_indirect_reentry(&self, root: PreparedCallable) -> Option<()> {
        use super::super::CoreOperationId;
        let mut pending = vec![root];
        let mut visited = HashSet::new();
        while let Some(target) = pending.pop() {
            if !visited.insert(target) { continue; }
            let body = self.calls.function_body(target.0,target.1,None)?;
            if !body.arms.is_empty() || !body.callable_escapes.is_empty() || !body.allocation_length_calls.is_empty()
                || !body.allocation_length_call_targets.is_empty() || body.structure.blocks.iter().any(|block| block.unsafe_context)
            { return None; }
            for call in &body.call_occurrences {
                let at = call.ordinal;
                let signature = body.checked_call_signatures.get(&at)?;
                match &body.resolved_call_site(at)?.target {
                    ResolvedCallTarget::Core(CoreOperationId::IntTrunc | CoreOperationId::IntExtend
                        | CoreOperationId::UintToFloat | CoreOperationId::SintToFloat
                        | CoreOperationId::FloatToSintTrunc | CoreOperationId::FloatToUintTrunc
                        | CoreOperationId::FloatTrunc | CoreOperationId::FloatExtend) => {}
                    ResolvedCallTarget::ModuleCallable { concrete: ConcreteCallSelection::Declaration, .. } => {
                        let child = super::authenticate_prepared_direct_edge(self.project,self.calls,target.0,body,at,signature)?;
                        if child == root {
                            if target != root { return None; }
                        } else { pending.push(child); }
                    }
                    _ => return None,
                }
            }
        }
        Some(())
    }

    #[cfg(test)]
    pub(super) fn formal_envelopes(&mut self, target: PreparedCallable, want: bool) -> Option<Inputs> {
        let frame = self.frame(target)?;
        self.formal_envelopes_at(target,want,initial_inputs(frame.body)?)?
    }

    #[cfg(test)]
    pub(super) fn formal_envelopes_at(&mut self, target: PreparedCallable, want: bool, input: Inputs) -> Option<Option<Inputs>> {
        let frame = self.frame(target)?;
        if !matches!(frame.body.boundary.results.as_slice(), [result] if result.ty == ScalarType::Bool) { return None; }
        self.facts(&frame, frame.output(frame.body.structure.root)?, want, input)
    }
}

// The no-call arm contributes no child history. An original exact
// by-value formal or typed literal can safely finish that arm.
fn independent_ranked_return_leaf(frame:Frame<'_>,at:OccurrenceOrdinal,ty:&ScalarType)->bool {
    frame.body.structure.checked_types.expressions.get(&at)==Some(ty)
        && (frame.formal(at)==Some(0) || frame.body.structure.prepared_range_literals.get(&at)
            .is_some_and(|literal|integer_literal_fits_type(literal,ty)))
}

/// A concrete recursive successor already selects a call-free return
/// arm. This proves a closed activation, not a decreasing backedge.
pub(super) fn exact_wrapped_successor_exits<'a>(
    project:&'a ScalarProject,calls:&'a ProjectCallSiteResults,target:PreparedCallable,
    recursive_site:OccurrenceOrdinal,ty:&ScalarType,value:&BigInt,
) -> Option<()> {
    let mut analysis=PreparedEnvelopes::new(project,calls);
    let frame=analysis.frame_without_formal_mutation(target)?;
    let body=frame.body;
    let st=&body.structure;
    let [slot]=body.boundary.parameters.as_slice() else {return None;};
    let [output]=body.boundary.results.as_slice() else {return None;};
    if &slot.ty!=ty || &output.ty!=ty || !integer_literal_fits_type(value,ty)
        || !body.checker_closed_calling_frame() || !body.callable_escapes.is_empty()
        || !body.allocation_length_call_targets.is_empty() || !st.module_storage_uses.is_empty()
        || st.blocks.iter().any(|block|block.unsafe_context)
    {return None;}
    let mut ordinary=body.call_occurrences.iter()
        .filter(|call|!st.checker_directives.contains_key(&call.ordinal));
    if ordinary.next()?.ordinal!=recursive_site || ordinary.next().is_some() {return None;}
    let OccurrenceNode::Expression(argument)=*st.edges.get(&(
        OccurrenceParent::Expression(recursive_site),OccurrenceEdge::CallArgument(0)))? else {return None;};
    let (_,BinaryOperator::IntegerMode(crate::scalar::IntegerArithmeticKind::Add, crate::scalar::IntegerArithmeticMode::Wrapping),_)=st.prepared_machine_integer_binary.get(&argument)?
        else {return None;};
    let result=frame.output(st.root)?;
    let ConditionalRegion::Value{condition,then_block,else_block,..}=body.conditionals.get(&result)?
        else {return None;};
    let block_calls=|block:usize| {
        let last=st.blocks.get(block)?.items.last()?;
        let BlockItemKind::FinalOutput(slot)=&last.kind else {return None;};
        Some(slot.output==0 && slot.expression==recursive_site)
    };
    let (reentry_when,exit)=match (block_calls(then_block.0)?,block_calls(else_block.0)?) {
        (true,false)=>(true,*else_block),
        (false,true)=>(false,*then_block),
        _=>return None,
    };
    let (end,preceding)=st.blocks.get(exit.0)?.items.split_last()?;
    let BlockItemKind::FinalOutput(slot)=&end.kind else {return None;};
    if slot.output!=0 || !independent_ranked_return_leaf(frame,slot.expression,ty)
        || preceding.iter().any(|item| !matches!(&item.kind,
            BlockItemKind::Evaluation{expression} if st.checker_directives.contains_key(expression)))
    {return None;}
    let row=Rc::new(vec![Some(Envelope::exact(value.clone()))].into());
    // Reject unknown/overapproximated guards; only a proven impossible
    // recursive arm on the actual next formal admits this activation.
    matches!(analysis.evaluate(frame,*condition,Need::Bool(reentry_when),Rc::clone(&row))?.lanes()?,None)
        .then_some(())?;
    analysis.evaluate(frame,*condition,Need::Bool(!reentry_when),row)?.lanes()??;
    Some(())
}

/// Close requirements on a storage-free independent scalar ingress.
/// None leaves the root with the ordinary symbolic search.
pub(super) fn close_independent_ranked_scalar<'a>(
    project:&'a ScalarProject,calls:&'a ProjectCallSiteResults,root:PreparedCallable,
) -> Option<bool> {
    let mut analysis=PreparedEnvelopes::new(project,calls);
    let mut target=root;
    let mut row=initial_requirement_inputs(calls.function_body(root.0,root.1,None)?)?;
    let mut incoming=None;
    let mut visited=HashSet::new();
    loop {
        if !visited.insert(target) {return None;}
        let frame=analysis.frame_without_formal_mutation(target)?;
        let body=frame.body;
        let st=&body.structure;
        let [formal]=frame.ids else {return None;};
        let [slot]=body.boundary.parameters.as_slice() else {return None;};
        let [result]=body.boundary.results.as_slice() else {return None;};
        let ty=&slot.ty;
        if !is_integer_type(ty) || result.ty!=*ty || !body.checker_closed_calling_frame()
            || !body.callable_escapes.is_empty() || !body.allocation_length_call_targets.is_empty()
            || !st.module_storage_uses.is_empty() || st.blocks.iter().any(|b|b.unsafe_context)
        {return None;}
        let mut ordinary=body.call_occurrences.iter()
            .filter(|at|!st.checker_directives.contains_key(&at.ordinal));
        let at=ordinary.next()?.ordinal;
        if ordinary.next().is_some() {return None;}
        let signature=body.checked_call_signatures.get(&at)?;
        let child=super::authenticate_prepared_direct_edge(project,calls,target.0,body,at,signature)?;
        if child==target {
            let edge:IncomingRangeEdge=incoming?;
            let [Some(values)]=row.as_mut_slice() else {return None;};
            let finish=super::stateful_provider::unary_strict_literal_rank_finish(body,target)?;
            // Include the original entry and every possible advancing
            // step; the verifier checks the actual typed backedge.
            values.high=values.high.clone().max(finish);
            let (_,sites)=analysis.prove_inductive_activation(&edge,&row)?;
            return (!sites.is_empty()).then_some(true);
        }
        if !st.checker_directives.is_empty() {return None;}
        let outer=frame.output(st.root)?;
        let selected=if outer==at {true} else {
            let ConditionalRegion::Value{condition,then_block,else_block,..}=body.conditionals.get(&outer)? else {return None;};
            let CheckerPredicate::Integer(guard)=st.checker_branches.get(condition)? else {return None;};
            if &guard.binding!=formal || &guard.ty!=ty {return None;}
            let yes=frame.output(*then_block)?;
            let no=frame.output(*else_block)?;
            (yes==at && independent_ranked_return_leaf(frame,no,ty))
                || (no==at && independent_ranked_return_leaf(frame,yes,ty))
        };
        let OccurrenceNode::Expression(argument)=*st.edges.get(&(
            OccurrenceParent::Expression(at),OccurrenceEdge::CallArgument(0)))? else {return None;};
        if !selected || frame.formal(argument)!=Some(0) {return None;}
        let [edge]:[IncomingRangeEdge;1]=analysis.direct_edge_envelopes(target,child,&row)?.try_into().ok()?;
        let Some(next)=edge.inputs.clone() else {return Some(false);};
        incoming=Some(edge);
        row=next;
        target=child;
    }
}

/// The failing activations at these depths have exactly the same
/// original prefix and repeat the same typed branch and call. Depth
/// denotes a structural path, not a concrete entry value.
pub(super) struct RankedScalarFailureDepths {
    pub(super) terminal:PreparedCallable,
    pub(super) requirement:OccurrenceOrdinal,
    pub(super) prefix:Rc<super::failure_search::IndependentRankedPrefix>,
    pub(super) depths:IntegerSet,
    pub(super) observed:bool,
    pub(super) edges:Vec<(PreparedCallable,OccurrenceOrdinal,PreparedCallable)>,
}

pub(super) fn ranked_scalar_failure_depths<'a>(
    project:&'a ScalarProject,calls:&'a ProjectCallSiteResults,root:PreparedCallable,
) -> Option<RankedScalarFailureDepths> {
    use super::failure_search::PathStep;
    use crate::scalar::reference::CheckerOrdinaryBoolean;
    use crate::scalar::symbolic_integer::IntegerIntersection;

    fn intersect(left:IntegerSet,right:IntegerSet)->IntegerSet {
        match left.intersection(&right) {
            IntegerIntersection::Unchanged=>left,
            IntegerIntersection::Changed(value)=>value,
            IntegerIntersection::Empty=>IntegerSet::default(),
        }
    }

    fn comparison(ty:&ScalarType,formal:&ReferenceBindingId,p:&super::super::checker_flow::IntegerPredicate)
        -> Option<IntegerSet> {
        if &p.ty!=ty || &p.binding!=formal {return None;}
        IntegerSet::from_type(ty)?.keep(&p.operator,&p.bound)
    }

    fn pure_predicate(ty:&ScalarType,formal:&ReferenceBindingId,root:&CheckerOrdinaryBoolean) -> Option<IntegerSet> {
        enum Task<'a> { Visit(&'a CheckerOrdinaryBoolean), And, Or, Not }
        let mut tasks=vec![Task::Visit(root)];
        let mut values=Vec::new();
        while let Some(task)=tasks.pop() {
            let value=match task {
                Task::Visit(CheckerOrdinaryBoolean::Constant(value))=>
                    if *value {IntegerSet::from_type(ty)?} else {IntegerSet::default()},
                Task::Visit(CheckerOrdinaryBoolean::Integer(p))=>comparison(ty,formal,p)?,
                Task::Visit(CheckerOrdinaryBoolean::And(pair))=>{
                    tasks.extend([Task::And,Task::Visit(&pair[1]),Task::Visit(&pair[0])]);continue;
                }
                Task::Visit(CheckerOrdinaryBoolean::Or(pair))=>{
                    tasks.extend([Task::Or,Task::Visit(&pair[1]),Task::Visit(&pair[0])]);continue;
                }
                Task::Visit(CheckerOrdinaryBoolean::Not(inner))=>{
                    tasks.extend([Task::Not,Task::Visit(inner)]);continue;
                }
                Task::Visit(_)=>return None,
                Task::And=>{let right=values.pop()?;intersect(values.pop()?,right)},
                Task::Or=>{let right=values.pop()?;values.pop()?.join(right)},
                Task::Not=>values.pop()?.complement_in_type(ty)?,
            };
            values.push(value);
        }
        (values.len()==1).then(||values.pop()).flatten()
    }

    let mut analysis=PreparedEnvelopes::new(project,calls);
    let mut target=root;
    let mut row=initial_requirement_inputs(calls.function_body(root.0,root.1,None)?)?;
    let mut visited=HashSet::new();
    let mut prefix=Vec::new();
    let mut edges=Vec::new();
    loop {
        if !visited.insert(target) {return None;}
        let source=&project.modules.get(target.0)?.source;
        let frame=analysis.frame_without_formal_mutation(target)?;
        let body=frame.body;
        let st=&body.structure;
        let [formal]=frame.ids else {return None;};
        let [slot]=body.boundary.parameters.as_slice() else {return None;};
        let [result]=body.boundary.results.as_slice() else {return None;};
        let ty=&slot.ty;
        if !is_integer_type(ty) || result.ty!=*ty || !body.checker_closed_calling_frame()
            || !body.callable_escapes.is_empty() || !body.allocation_length_call_targets.is_empty()
            || !st.module_storage_uses.is_empty() || st.blocks.iter().any(|b|b.unsafe_context)
        {return None;}
        let mut ordinary=body.call_occurrences.iter().filter(|at|!st.checker_directives.contains_key(&at.ordinal));
        let at=ordinary.next()?.ordinal;
        if ordinary.next().is_some() {return None;}
        let span=|at:OccurrenceOrdinal| Some(wosy_syntax::SourceSpan::new(source.clone(),body.occurrences.get(at.0)?.span));
        let site=span(at)?;
        let signature=body.checked_call_signatures.get(&at)?;
        let child=super::authenticate_prepared_direct_edge(project,calls,target.0,body,at,signature)?;
        edges.push((target,at,child));
        let outer=frame.output(st.root)?;
        let OccurrenceNode::Expression(argument)=*st.edges.get(&(
            OccurrenceParent::Expression(at),OccurrenceEdge::CallArgument(0)))? else {return None;};

        if child==target {
            let ConditionalRegion::Value{condition,then_block,else_block,..}=body.conditionals.get(&outer)? else {return None;};
            let CheckerPredicate::Integer(guard)=st.checker_branches.get(condition)? else {return None;};
            if &guard.binding!=formal || &guard.ty!=ty {return None;}
            let (recur,exit,taken,descending)=match guard.operator {
                BinaryOperator::Less=>(*then_block,*else_block,true,false),
                BinaryOperator::GreaterEqual=>(*else_block,*then_block,false,false),
                BinaryOperator::Greater=>(*then_block,*else_block,true,true),
                BinaryOperator::LessEqual=>(*else_block,*then_block,false,true),
                _=>return None,
            };
            if frame.formal(frame.output(exit)?)!=Some(0) {return None;}
            let [require,tail]=st.blocks.get(recur.0)?.items.as_slice() else {return None;};
            let BlockItemKind::Evaluation{expression:requirement}=require.kind else {return None;};
            let BlockItemKind::FinalOutput(output)=&tail.kind else {return None;};
            if output.output!=0 || output.expression!=at || st.checker_directives.len()!=1 {return None;}
            let finish=&guard.bound;
            // Authenticate the translation from the same entry formal.
            // The strict branch guarantees a typed non-wrapping step.
            let (left,operator,right)=st.prepared_range_binary.get(&argument)
                .or_else(||st.prepared_machine_integer_binary.get(&argument))?;
            // For +@ as for ordinary +, the independent whole-row
            // proof below requires that no accepted edge can wrap.
            let (actual_formal,step_at,subtract)=match operator {
                BinaryOperator::Add|BinaryOperator::IntegerMode(crate::scalar::IntegerArithmeticKind::Add, crate::scalar::IntegerArithmeticMode::Wrapping) if frame.formal(*left)==Some(0)=>(*left,*right,false),
                BinaryOperator::Add|BinaryOperator::IntegerMode(crate::scalar::IntegerArithmeticKind::Add, crate::scalar::IntegerArithmeticMode::Wrapping) if frame.formal(*right)==Some(0)=>(*right,*left,false),
                BinaryOperator::Subtract if frame.formal(*left)==Some(0)=>(*left,*right,true),
                _=>return None,
            };
            let amount=st.prepared_range_literals.get(&step_at)?;
            let delta=if subtract {-amount}else{amount.clone()};
            let zero=BigInt::from(0);
            let (minimum,maximum)=super::super::typecheck::integer_bounds(ty)?;
            if (if descending {delta>=zero || finish+1u8+&delta<minimum}
                else {delta<=zero || finish-1u8+&delta>maximum})
                || [argument,actual_formal,step_at].into_iter().any(|at|st.checked_types.expressions.get(&at)!=Some(ty))
            {return None;}
            let step=if descending {-delta}else{delta};
            let directive=st.checker_directives.get(&requirement)?;
            if directive.operation!=CheckerOperation::Require || !directive.output.state_files.is_empty()
                || !matches!(directive.output.code_value,CheckerCode::Literal(_)) || directive.output.has_module_values
            {return None;}
            let passing=match directive.predicate.as_ref() {
                Some(CheckerPredicate::Boolean(value))=>
                    if *value {IntegerSet::from_type(ty)?} else {IntegerSet::default()},
                Some(CheckerPredicate::Integer(p))=>comparison(ty,formal,p)?,
                None=>pure_predicate(ty,formal,st.checker_ordinary_booleans.get(&requirement)?)?,
                _=>return None,
            };
            let [Some(entry)]=row.as_slice() else {return None;};
            let guard_order=if descending {BinaryOperator::Greater}else{BinaryOperator::Less};
            let failed=passing.complement_in_type(ty)?
                .keep_relation(IntegerRelation::from_operator(&guard_order)?,finish);
            // Reflect decreasing ranks only in the abstract domain.
            // In particular, reflecting signed MIN is not a target
            // operation. Each depths interval stays exact and compact.
            let (low,high,failed,observed)=if descending {
                (-&entry.high,-&entry.low,failed.affine_unit(true,&zero,false),&entry.high>finish)
            } else {
                (entry.low.clone(),entry.high.clone(),failed,&entry.low<finish)
            };
            let floor_div=|n:BigInt| {
                let q=&n/&step;
                if n<zero && &n%&step!=zero {q-1u8}else{q}
            };
            let mut depths=IntegerSet::default();
            for (lo,hi) in failed.intervals() {
                let first=(-floor_div(&high-lo)).max(zero.clone());
                let last=floor_div(hi-&low);
                if let Some(range)=IntegerSet::closed_interval(first,last) {
                    depths=depths.join(range);
                }
            }
            let prefix=Rc::new(super::failure_search::IndependentRankedPrefix::new(
                prefix,span(*condition)?,taken,site));
            return Some(RankedScalarFailureDepths {terminal:target,requirement,prefix,
                depths,observed,edges});
        }
        if !st.checker_directives.is_empty() || frame.formal(argument)!=Some(0) {return None;}
        if outer!=at {
            let ConditionalRegion::Value{condition,then_block,else_block,..}=body.conditionals.get(&outer)? else {return None;};
            let CheckerPredicate::Integer(guard)=st.checker_branches.get(condition)? else {return None;};
            // A monotone unary cut keeps the selected row contiguous.
            if &guard.binding!=formal || &guard.ty!=ty || !matches!(guard.operator,
                BinaryOperator::Less|BinaryOperator::LessEqual|BinaryOperator::Greater|BinaryOperator::GreaterEqual)
            {return None;}
            let yes=frame.output(*then_block)?;
            let no=frame.output(*else_block)?;
            let accepted=if yes==at && independent_ranked_return_leaf(frame,no,ty) {true}
                else if no==at && independent_ranked_return_leaf(frame,yes,ty) {false} else {return None;};
            // Use the exact prepared comparison here, not a superset
            // envelope from a fallback evaluator: the latter is enough
            // for a proof, but not enough to select a failure path.
            let relation=IntegerRelation::from_operator(&guard.operator)?;
            let relation=if accepted {relation}else{relation.complement()};
            let [Some(origin)]=row.as_mut_slice() else {return None;};
            let selected=IntegerSet::closed_interval(origin.low.clone(),origin.high.clone())?
                .keep_relation(relation,&guard.bound);
            let mut intervals=selected.intervals();
            let (lower,upper)=intervals.next()?;
            if intervals.next().is_some() {return None;}
            origin.low=lower.clone();
            origin.high=upper.clone();
            prefix.push(PathStep::Branch{condition:span(*condition)?,accepted});
        }
        prefix.push(PathStep::Call(site));
        target=child;
    }
}

pub(super) fn occurrence_parents(body:&FunctionCallSites) -> Option<HashMap<OccurrenceParent,(OccurrenceParent,OccurrenceEdge)>> {
    let mut parents = HashMap::new();
    for (&(parent,edge), &child) in &body.structure.edges {
        let child = match child {
            OccurrenceNode::Expression(at) => OccurrenceParent::Expression(at),
            OccurrenceNode::Place(at) => OccurrenceParent::Place(at),
            OccurrenceNode::Block(at) => OccurrenceParent::Block(at),
        };
        if parents.insert(child,(parent,edge)).is_some() { return None; }
    }
    Some(parents)
}

#[derive(Clone)]
struct RadixContribution { divisor: BigInt, quotient: BigInt }

fn exact_radix_bounds(
    range: &Envelope, divisor: &BigInt, x: &BigInt, quotient: &BigInt, constant: &BigInt,
) -> Option<Envelope> {
    use num_bigint::Sign::{Minus, NoSign, Plus};
    if divisor.sign() != Plus { return None; }
    let first = &range.low / divisor;
    let last = &range.high / divisor;
    let overlap = divisor - 1u8;
    let candidates = [&first + 1u8, &last - 1u8, first, last,
        BigInt::from(-1i8), BigInt::default(), BigInt::from(1u8)];
    let mut out: Option<Envelope> = None;
    for block in candidates {
        let center = &block * divisor;
        let (lo, hi) = match block.sign() {
            Minus => (&center - &overlap, center),
            Plus => (center.clone(), &center + &overlap),
            NoSign => (-&overlap, overlap.clone()),
        };
        let lo = lo.max(range.low.clone());
        let hi = hi.min(range.high.clone());
        if lo > hi { continue; }
        let at = |n: &BigInt| x*n + quotient*(n/divisor) + constant;
        let bounds = Envelope::exact(at(&lo)).hull(Envelope::exact(at(&hi)));
        out = Some(match out.take() { Some(old) => old.hull(bounds), None => bounds });
    }
    out
}

#[derive(Clone)]
struct GuardedIntegerTerm { axis: Option<usize>, terms: [BigInt; 3], radix: Option<RadixContribution> }

impl GuardedIntegerTerm {
    fn literal(value: BigInt) -> Self { Self { axis: None, terms: [value, BigInt::default(), BigInt::default()], radix:None } }
    fn formal(axis: usize) -> Self { Self { axis: Some(axis), terms: [BigInt::default(), 1u8.into(), BigInt::default()], radix:None } }

    fn combine(&self, op: &BinaryOperator, rhs: &Self) -> Option<Self> {
        let axis = match (self.axis, rhs.axis) {
            (Some(a), Some(b)) if a != b => return None,
            (Some(a), _) | (_, Some(a)) => Some(a),
            _ => None,
        };
        if matches!(op, BinaryOperator::Multiply) {
            if let Some(k)=self.constant() { return Some(rhs.scale(k)); }
            if let Some(k)=rhs.constant() { return Some(self.scale(k)); }
            if self.radix.is_some() || rhs.radix.is_some() { return None; }
        }
        let radix = self.merge_radix(rhs,matches!(op,BinaryOperator::Subtract))?;
        let terms = match op {
            BinaryOperator::Add => std::array::from_fn(|i| &self.terms[i]+&rhs.terms[i]),
            BinaryOperator::Subtract => std::array::from_fn(|i| &self.terms[i]-&rhs.terms[i]),
            BinaryOperator::Multiply => {
                let [a,b,c] = &self.terms;
                let [d,e,f] = &rhs.terms;
                if (c*f).bits() != 0 || (b*f+c*e).bits() != 0 { return None; }
                [a*d, a*e+b*d, a*f+b*e+c*d]
            }
            _ => return None,
        };
        Some(Self { axis, terms, radix })
    }

    fn checked_fixed_radix(
        &self, op: &BinaryOperator, rhs: &Self, ty: &ScalarType, input: &RangeRow,
    ) -> Option<Self> {
        let divisor = rhs.constant()?;
        if divisor.bits() == 0 { return None; }
        let operate = |n: &BigInt| super::super::checker_flow::apply_observed_integer_operator(
            ty, op, n.clone(), divisor.clone(),
        );
        if let Some(value) = self.constant() { return Some(Self::literal(operate(value)?)); }
        // Only the unchanged formal or its exact immutable alias is the radix
        // dividend. A shifted/computed dividend requires a different relation.
        if self.radix.is_some() || self.terms[0].bits()!=0 || self.terms[2].bits()!=0
            || self.terms[1] != BigInt::from(1u8)
        { return None; }
        let axis = self.axis?;
        let range = input.get(axis)?.as_ref()?;
        // In either signed operation MIN/-1 is a real unavailable primitive
        // even though the mathematical remainder would be representable.
        operate(&range.low)?;
        operate(&range.high)?;
        let magnitude = if divisor.sign()==num_bigint::Sign::Minus { -divisor } else { divisor.clone() };
        let (coefficient, quotient) = match op {
            BinaryOperator::Divide => (BigInt::default(),
                BigInt::from(if divisor.sign()==num_bigint::Sign::Minus { -1i8 } else { 1i8 })),
            BinaryOperator::Remainder => (BigInt::from(1u8), -&magnitude),
            _ => return None,
        };
        Some(Self { axis:Some(axis), terms:[BigInt::default(),coefficient,BigInt::default()],
            radix:Some(RadixContribution{ divisor:magnitude, quotient }) })
    }

    fn constant(&self) -> Option<&BigInt> {
        (self.axis.is_none() && self.radix.is_none()).then_some(&self.terms[0])
    }

    fn scale(&self, k: &BigInt) -> Self {
        let radix = self.radix.as_ref().and_then(|existing| {
            let quotient = &existing.quotient*k;
            (quotient.bits()!=0).then(|| RadixContribution { divisor:existing.divisor.clone(),quotient })
        });
        Self { axis:self.axis, terms:std::array::from_fn(|i| &self.terms[i]*k),radix }
    }

    fn merge_radix(&self, rhs:&Self, subtract:bool) -> Option<Option<RadixContribution>> {
        let combined = match (&self.radix,&rhs.radix) {
            (None,None) => return Some(None),
            (Some(l),None) => l.clone(),
            (None,Some(r)) if subtract => RadixContribution { divisor:r.divisor.clone(),quotient:-&r.quotient },
            (None,Some(r)) => r.clone(),
            (Some(l),Some(r)) if l.divisor==r.divisor => RadixContribution {
                divisor:l.divisor.clone(),
                quotient:if subtract { &l.quotient-&r.quotient } else{ &l.quotient+&r.quotient },
            },
            _ => return None,
        };
        Some((combined.quotient.bits()!=0).then_some(combined))
    }

    fn bounds(&self, input: &RangeRow) -> Option<Envelope> {
        let Some(axis) = self.axis else { return Some(Envelope::exact(self.terms[0].clone())); };
        let range = input.get(axis)?.as_ref()?;
        let [c,b,a] = &self.terms;
        if let Some(radix) = &self.radix {
            if a.bits()!=0 { return None; }
            return exact_radix_bounds(range,&radix.divisor,b,&radix.quotient,c);
        }
        let at = |x: &BigInt| (a*x+b)*x+c;
        let mut bounds = Envelope::exact(at(&range.low)).hull(Envelope::exact(at(&range.high)));
        // Either endpoint or an integer neighbour of the real vertex.
        if a.bits() != 0 {
            let center = -b / (a*2u8);
            for offset in [-1i8, 0, 1] {
                let point = &center + offset;
                if range.low <= point && point <= range.high { bounds = bounds.hull(Envelope::exact(at(&point))); }
            }
        }
        Some(bounds)
    }
}

#[derive(Clone)]
struct DifferenceTerm {
    axis:Option<usize>, // None is the exact zero origin.
    offset:BigInt,
}

type DifferenceNode=Option<usize>;
type DistanceMap=HashMap<DifferenceNode,BigInt>;

#[derive(Default)]
struct DifferenceBounds {
    constraints:HashMap<(DifferenceNode,DifferenceNode),BigInt>,
    distance:std::cell::RefCell<HashMap<DifferenceNode,Option<DistanceMap>>>,
}

impl DifferenceBounds {
    fn add(&mut self,from:DifferenceNode,to:DifferenceNode,bound:BigInt) {
        let slot=self.constraints.entry((from,to));
        match slot {
            std::collections::hash_map::Entry::Vacant(slot)=>{slot.insert(bound);}
            std::collections::hash_map::Entry::Occupied(mut slot) if &bound<slot.get()=>{slot.insert(bound);}
            _=>return,
        }
        self.distance.get_mut().clear();
    }

    fn bound(&mut self,axis:usize,bounds:&Envelope){
        self.add(None,Some(axis),bounds.high.clone());
        self.add(Some(axis),None,-&bounds.low);
    }

    fn assume(&mut self,left:&DifferenceTerm,right:&DifferenceTerm,relation:IntegerRelation) {
        use std::cmp::Ordering::*;
        let equal=relation.accepts(Equal);
        let strict=BigInt::from(u8::from(!equal));
        if !relation.accepts(Greater) {
            self.add(right.axis,left.axis,&right.offset-&left.offset-&strict);
        }
        if !relation.accepts(Less) {
            self.add(left.axis,right.axis,&left.offset-&right.offset-&strict);
        }
    }

    fn shortest(&self,source:DifferenceNode)->Option<DistanceMap> {
        let nodes=self.constraints.keys().flat_map(|&(a,b)|[a,b]).chain([source]).collect::<HashSet<_>>();
        let mut distances=HashMap::from([(source,BigInt::from(0))]);
        // Shortest simple path has at most |vertices|-1 edges. The
        // final relaxation detects inconsistent model constraints instead
        // of manufacturing a proof from a solver iteration ceiling.
        for round in 0..nodes.len(){
            let mut changed=false;
            for (&(from,to),limit) in &self.constraints {
                let Some(prior)=distances.get(&from) else{continue;};
                let best=prior+limit;
                if distances.get(&to).is_none_or(|known|&best<known){
                    if round+1==nodes.len(){return None;}
                    distances.insert(to,best);
                    changed=true;
                }
            }
            if !changed{break;}
        }
        Some(distances)
    }

    fn difference(&self,left:&DifferenceTerm,right:&DifferenceTerm)->Option<BigInt>{
        let mut cache=self.distance.borrow_mut();
        let distances=cache.entry(right.axis).or_insert_with(||self.shortest(right.axis)).as_ref()?;
        Some(distances.get(&left.axis)?+&left.offset-&right.offset)
    }

    fn proves(&self,left:&DifferenceTerm,right:&DifferenceTerm,relation:IntegerRelation)->bool {
        use std::cmp::Ordering::*;
        let lr=self.difference(left,right);
        let rl=self.difference(right,left);
        let zero=BigInt::from(0);
        (relation.accepts(Less)||rl.as_ref().is_some_and(|v|v<=&zero))
            && (relation.accepts(Greater)||lr.as_ref().is_some_and(|v|v<=&zero))
            && (relation.accepts(Equal)||lr.as_ref().is_some_and(|v|v<&zero)||rl.as_ref().is_some_and(|v|v<&zero))
    }

    fn represents(&self,term:&DifferenceTerm,ty:&Envelope)->bool{
        let min=DifferenceTerm{axis:None,offset:ty.low.clone()};
        let max=DifferenceTerm{axis:None,offset:ty.high.clone()};
        self.difference(&min,term).is_some_and(|v|v.sign()!=num_bigint::Sign::Plus)
           && self.difference(term,&max).is_some_and(|v|v.sign()!=num_bigint::Sign::Plus)
    }
}

fn contained(outer: &Inputs, inner: &Inputs) -> bool {
    outer.len() == inner.len() && outer.iter().zip(inner).all(|(limit,candidate)| match (limit,candidate) {
        (Some(a),Some(b)) => b.low <= b.high && a.low <= b.low && a.high >= b.high,
        (None,None) => true,
        (None,Some(b)) => b.low <= b.high && b.low.sign() != num_bigint::Sign::Minus && b.high.bits() <= 1,
        _ => false,
    })
}

fn comparison_possible(left: &Envelope, right: &Envelope, relation: IntegerRelation) -> bool {
    use std::cmp::Ordering::{Equal, Greater, Less};
    (left.low < right.high && relation.accepts(Less))
        || (left.low <= right.high && right.low <= left.high && relation.accepts(Equal))
        || (left.high > right.low && relation.accepts(Greater))
}

// Integer predicates may not need every formal to be an integer. A float
// slot here is deliberately opaque: the typed evaluator cannot refine or
// read it as either Bool or Int. Other entry/induction lanes stay unchanged.
fn initial_requirement_inputs(body: &FunctionCallSites) -> Option<Inputs> {
    body.boundary.parameters.iter().map(|p| match &p.ty {
        ScalarType::Bool | ScalarType::F32 | ScalarType::F64 => Some(None),
        ty => Envelope::whole(ty).map(Some),
    }).collect()
}

fn initial_inputs(body: &FunctionCallSites) -> Option<Inputs> {
    body.boundary.parameters.iter().map(|p| if p.ty == ScalarType::Bool { Some(None) }
        else { Envelope::whole(&p.ty).map(Some) }).collect()
}

fn join(left: Lanes, right: Lanes) -> Lanes {
    match (left,right) {
        (Some(left),Some(right)) => {
            if Rc::ptr_eq(&left,&right) { return Some(left); }
            let (left,mut right)=(Rc::unwrap_or_clone(left),Rc::unwrap_or_clone(right));
            let formals=left.formals.into_iter().zip(right.formals).map(|(l,r)|match (l,r) {
                (Some(l),Some(r)) => Some(l.hull(r)),
                _ => None,
            }).collect();
            let snapshots=left.snapshots.into_iter().filter_map(|(key,bound)| {
                Some((key,bound.hull(right.snapshots.remove(&key)?)))
            }).collect();
            Some(Rc::new(RangeRow {formals,snapshots}))
        }
        (left,right) => left.or(right),
    }
}

fn intersect_comparison(
    target: &mut Envelope, op: &super::super::BinaryOperator, want: bool, other: &Envelope, reverse: bool,
) -> Option<()> {
    use super::super::BinaryOperator::*;
    if let Some((hi, strict)) = match (op,want,reverse) {
        (Less,true,false) | (LessEqual,false,true) | (Greater,true,true) | (GreaterEqual,false,false) => Some((true,true)),
        (LessEqual,true,false) | (Less,false,true) | (GreaterEqual,true,true) | (Greater,false,false) => Some((true,false)),
        (Greater,true,false) | (GreaterEqual,false,true) | (Less,true,true) | (LessEqual,false,false) => Some((false,true)),
        (GreaterEqual,true,false) | (Greater,false,true) | (LessEqual,true,true) | (Less,false,false) => Some((false,false)),
        (Equal,true,_) | (NotEqual,false,_) => {
            target.low = std::cmp::max(target.low.clone(),other.low.clone());
            target.high = std::cmp::min(target.high.clone(),other.high.clone());
            None
        }
        (Equal,false,_) | (NotEqual,true,_) => None,
        _ => return None,
    } {
        if hi {
            target.high = std::cmp::min(target.high.clone(), &other.high - u8::from(strict));
        } else {
            target.low = std::cmp::max(target.low.clone(), &other.low + u8::from(strict));
        }
    }
    Some(())
}

#[test]
fn signed_fixed_divisor_envelopes_cover_every_returning_value() {
    use super::super::BinaryOperator::{Divide, Remainder};
    let range = |low: i32, high: i32| Envelope { low: low.into(), high: high.into() };
    for divisor in [-12i32, -4, -1, 1, 4, 12] {
        for lo in -9..=9 {
            for hi in lo..=9 {
                let argument = range(lo, hi);
                let denominator = range(divisor, divisor);
                let quo = argument.clone().binary(&Divide, denominator.clone(), &ScalarType::I32).unwrap();
                let rem = argument.binary(&Remainder, denominator, &ScalarType::I32).unwrap();
                let quotients = [lo / divisor, hi / divisor];
                assert_eq!(quo, range(*quotients.iter().min().unwrap(), *quotients.iter().max().unwrap()));
                for x in lo..=hi {
                    let exact = BigInt::from(x % divisor);
                    assert!(rem.low <= exact && exact <= rem.high);
                }
            }
        }
    }
    for operation in [Divide,Remainder] {
        assert_eq!(range(i32::MIN,i32::MIN).binary(&operation,range(-1,-1),&ScalarType::I32),
            Some(range(i32::MIN,i32::MAX)));
        assert_eq!(range(1,9).binary(&operation,range(0,0),&ScalarType::I32),
            Some(range(i32::MIN,i32::MAX)));
    }
}

#[test]
fn interval_products_enclose_exact_results_and_never_ignore_overflow() {
    use super::super::BinaryOperator::Multiply;
    let range = |low: i32, high: i32| Envelope { low: low.into(), high: high.into() };
    for low in -4..=4 {
        for high in low..=4 {
            for lhs in -4..=4 {
                for rhs in lhs..=4 {
                    let product=range(low,high).binary(&Multiply,range(lhs,rhs),&ScalarType::I8);
                    let concrete=(low..=high).flat_map(|a|(lhs..=rhs).map(move|b|a*b));
                    assert_eq!(product,Some(range(concrete.clone().min().unwrap(),concrete.max().unwrap())));
                }
            }
        }
    }
    for (ty,a,b,expected) in [
        (ScalarType::U8,(2,3),(4,6),(8,18)),
        (ScalarType::U8,(100,128),(1,2),(0,255)),
        (ScalarType::I8,(-128,-120),(-1,0),(-128,127)),
    ] {
        assert_eq!(range(a.0,a.1).binary(&Multiply,range(b.0,b.1),&ty),Some(range(expected.0,expected.1)));
    }
}
