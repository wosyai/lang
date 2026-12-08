//! Execute an authenticated scalar call on the current observed row. There
//! is no speculative state, ambient entry or external effects in this lane.
use super::*;
use super::ordered_float_prefix::{self,ExactValue,ObservedStep,ObservedTrace};
use super::super::checker_flow::{ProjectedStorage,apply_observed_integer_operator,charge_call_work,observed_f32_array};
use super::super::reference::{BlockOrdinal,OccurrenceEdge,OccurrenceNode,OccurrenceParent,PlainNameIdentity};
use super::super::control::AssignmentReplacement;
use std::collections::BTreeMap;
use wosy_syntax::SourceSpan;

#[derive(Clone)]
struct Place {
    declaration: SourceSpan,
    selectors: Vec<(OccurrenceOrdinal,u64)>,
    ty: ScalarType,
    field: Option<super::super::ScalarStructFieldId>,
}

impl Place {
    fn indexed(body:&FunctionCallSites,site:OccurrenceOrdinal,ty:&ScalarType,owner:&SourceIdentity) -> Option<Self> {
        use super::super::reference::NamedPlaceRootIdentity;
        let st = &body.structure;
        if st.checked_types.places.get(&site)? != ty { return None; }
        if let Some(field) = st.projected_place_fields.get(&site).filter(|_| matches!(ty,ScalarType::I32|ScalarType::U8|ScalarType::F32|ScalarType::F64)) {
            let OccurrenceNode::Place(base) = *st.edges.get(&(OccurrenceParent::Place(site),OccurrenceEdge::PlaceBase))? else { return None; };
            let base_ty = st.checked_types.places.get(&base)?;
            if *base_ty != ScalarType::Struct(field.structure.clone()) { return None; }
            let (declaration, selectors) = if let Some(NamedPlaceRootIdentity::ModuleValue(declaration)) = body.prepared_named_place_root(base) {
                (declaration, Vec::new())
            } else {
                let checked=observed_f32_array::typed_provider_place(body,base,base_ty)?;
                (checked.declaration,checked.selectors)
            };
            return (&declaration.source==owner)
                .then(|| Self { declaration:declaration.clone(), selectors, ty:ty.clone(),field:Some(field.clone()) });
        }
        let checked=observed_f32_array::typed_provider_place(body,site,ty)?;
        if !(matches!(ty,ScalarType::F32|ScalarType::F64)
            || is_integer_type(ty) && (checked.selectors.len()==1 || matches!(ty,ScalarType::I32|ScalarType::U16|ScalarType::U8)))
            || &checked.declaration.source!=owner { return None; }
        Some(Self { declaration:checked.declaration.clone(),selectors:checked.selectors,ty:ty.clone(),field:None })
    }

    fn cell(&self, indices:Vec<ExactValue>) -> Option<observed_f32_array::Cell> {
        if indices.len()!=self.selectors.len() { return None; }
        let indices=indices.into_iter().zip(self.selectors.iter().rev()).map(|(value,(_,length))| {
            let ExactValue::Integer(ScalarType::U64,value)=value else { return None; };
            let value=u64::try_from(&value).ok()?;
            (value<*length).then_some(value)
        }).collect::<Option<Box<[_]>>>()?;
        Some(observed_f32_array::Cell { declaration:self.declaration.clone(),indices })
    }
}

#[derive(Clone,Copy)]
enum Output { Unit, Scalar }

struct Activation {
    target: PreparedCallable,
    slots: HashMap<ReferenceBindingId,ExactValue>,
    rank: Option<usize>,
    counter_entry: Option<(i32,i32)>,
    field_rank_entry: Option<u64>,
    value_base: usize,
    entered_at: Option<SourceSpan>,
}

enum Task {
    Block(BlockOrdinal,usize,Output),
    Eval(OccurrenceOrdinal),
    DropUnit,
    DropInteger(ScalarType),
    Bind(ReferenceBindingId,ScalarType),
    ReplaceLocal(ReferenceBindingId,ScalarType),
    Read(Place),
    WritePlace(Place),
    Write(Place,ExactValue),
    Binary(BinaryOperator),
    Not,
    Negate(ScalarType),
    NegateF32,
    NegateF64,
    Requirement(OccurrenceOrdinal),
    Branch(OccurrenceOrdinal,BlockOrdinal,Option<BlockOrdinal>,Output),
    Short(OccurrenceOrdinal,bool,OccurrenceOrdinal),
    RecordEvaluatedRight(OccurrenceOrdinal),
    Call(OccurrenceOrdinal,usize,Option<super::PreparedCallbackRoute>),
    Finish(Option<SourceSpan>,ScalarType),
}

// Unit is only an ordering token. Scalar proof values remain finite/exact.
enum ResultValue { Unit, Scalar(ExactValue) }

fn scalar(value:ResultValue) -> Option<ExactValue> {
    let ResultValue::Scalar(value)=value else { return None; };
    Some(value)
}

fn ordinary_binary(op:&BinaryOperator,l:ExactValue,r:ExactValue) -> Option<ExactValue> {
    use super::super::symbolic_integer::IntegerRelation;
    use ExactValue::*;
    match (l,r) {
        (Integer(t,l),Integer(u,r)) if t==u => {
            if let Some(relation)=IntegerRelation::from_operator(op) { return Some(Boolean(relation.accepts(l.cmp(&r)))); }
            Some(Integer(t.clone(),apply_observed_integer_operator(&t,op,l,r)?))
        }
        (Enum(l,a),Enum(r,b)) if l==r => match op {
            BinaryOperator::Equal=>Some(Boolean(a==b)),
            BinaryOperator::NotEqual=>Some(Boolean(a!=b)),
            _=>None,
        },
        (F32(l),F32(r)) => {
            if let Some(relation)=IntegerRelation::from_operator(op) {
                return Some(Boolean(relation.accepts(f32::from_bits(l.0).partial_cmp(&f32::from_bits(r.0))?)));
            }
            Some(F32(l.binary(op,r)?))
        }
        (F64(l),F64(r)) => {
            use super::ranked_float::Atom;
            let (left,right) = (Atom::Double(l),Atom::Double(r));
            if !left.finite() || !right.finite() { return None; }
            if let Some(relation) = IntegerRelation::from_operator(op) {
                return Some(Boolean(relation.accepts(left.compare(right)?)));
            }
            let Atom::Double(bits) = left.arithmetic(right,op)? else { return None; };
            Some(F64(bits))
        }
        _ => None,
    }
}

fn direct_symbol<'a>(project:&'a ScalarProject,calls:&'a ProjectCallSiteResults,target:PreparedCallable)
    -> Option<(&'a ScalarFunction,&'a FunctionCallSites,ScalarType)> {
    let ScalarItem::Function(function)=project.modules.get(target.0)?.items.get(target.1)? else { return None; };
    let body=calls.function_body(target.0,target.1,None)?;
    if !function.generic_parameters.is_empty() || !body.arms.is_empty() || !body.callable_escapes.is_empty()
        || body.contextual_formal().is_some() || !body.allocation_length_calls.is_empty()
        || (has_callable_obligations(body) && !(supports_observed_requirements(body,|_,_|true)
            || (matches!(body.boundary.results.as_slice(), [result] if is_integer_type(&result.ty))
                && has_supported_observed_requirements(body,|_,_|true))))
    { return None; }
    let [return_slot]=body.boundary.results.as_slice() else { return None; };
    Some((function,body,return_slot.ty.clone()))
}

fn rank_argument(body:&FunctionCallSites, call:OccurrenceOrdinal, slot:usize, formal:&ReferenceBindingId) -> Option<()> {
    let OccurrenceNode::Expression(arg)=body.structure.edges.get(&(
        OccurrenceParent::Expression(call),OccurrenceEdge::CallArgument(slot)))? else { return None; };
    let (left,BinaryOperator::Subtract,right)=body.structure.prepared_range_binary.get(arg)? else { return None; };
    if body.structure.checked_types.expressions.get(arg)?!=&ScalarType::I32
        || !matches!(body.prepared_plain_name(*left),Some(PlainNameIdentity::Lexical(id)) if id==formal)
        || body.structure.prepared_range_literals.get(right)?!=&BigInt::from(1)
    { return None; }
    Some(())
}

fn rank_value(value:&ExactValue) -> Option<i32> {
    let ExactValue::Integer(ScalarType::I32,value)=value else { return None; };
    i32::try_from(value).ok()
}

fn requirement_condition(body:&FunctionCallSites,at:OccurrenceOrdinal) -> Option<(OccurrenceOrdinal,bool,bool)> {
    let st=&body.structure;
    let directive=st.checker_directives.get(&at)?;
    if directive.operation!=CheckerOperation::Require || !directive.output.state_files.is_empty()
        || directive.output.has_module_values || !matches!(directive.output.code_value,CheckerCode::Literal(_)) { return None; }
    let OccurrenceNode::Expression(condition)=st.edges.get(&(OccurrenceParent::Expression(at),OccurrenceEdge::CallArgument(0)))?
        else { return None; };
    if st.checked_types.expressions.get(condition)?!=&ScalarType::Bool
        || body.occurrences.get(condition.0)?.span!=directive.condition { return None; }
    let mut indexed=false;
    let mut module_state=false;
    let mut pending=vec![*condition];
    while let Some(at)=pending.pop() {
        let ty=st.checked_types.expressions.get(&at)?;
        if let Some(cut)=body.short_circuits.get(&at) {
            if *ty!=ScalarType::Bool { return None; }
            pending.extend([cut.right,cut.left]);
        } else if let Some(ConditionalRegion::Value {condition,then_block,else_block,resume,..})=body.conditionals.get(&at) {
            if *resume!=at || st.checked_types.expressions.get(condition)?!=&ScalarType::Bool { return None; }
            pending.push(*condition);
            for block in [then_block,else_block] {
                let block=st.blocks.get(block.0)?;
                let (item,prefix)=block.items.split_last()?;
                for item in prefix {
                    let BlockItemKind::Binding(binding)=&item.kind else { return None; };
                    let BindingInitialization::Outputs(outputs)=&binding.initialization else { return None; };
                    let [slot]=binding.receivers() else { return None; };
                    if !outputs.secondary.is_empty() || slot.contextual_storage.is_some()
                        || !(is_integer_type(&slot.ty) || matches!(slot.ty,ScalarType::Bool|ScalarType::F32|ScalarType::F64))
                        || st.checked_types.expressions.get(&outputs.primary)?!=&slot.ty { return None; }
                    pending.push(outputs.primary);
                }
                let BlockItemKind::FinalOutput(slot)=item.kind else { return None; };
                if block.unsafe_context || slot.output!=0 || st.checked_types.expressions.get(&slot.expression)?!=ty { return None; }
                pending.push(slot.expression);
            }
        } else if let Some((left,_,right))=st.prepared_range_binary.get(&at).or_else(||st.prepared_machine_integer_binary.get(&at)) {
            if *ty!=ScalarType::Bool && !is_integer_type(ty) { return None; }
            pending.extend([*right,*left]);
        } else if let Some((left,_,right))=st.projected_f32_comparisons.get(&at).or_else(||st.projected_f32_math.get(&at)) {
            if !matches!(ty,ScalarType::Bool|ScalarType::F32) { return None; }
            pending.extend([*right,*left]);
        } else if let Some((left,_,right))=st.observed_f64_binary.get(&at) {
            if !matches!(ty,ScalarType::Bool|ScalarType::F64) { return None; }
            pending.extend([*right,*left]);
        } else if let Some(leaf)=st.observed_f64_negations.get(&at) {
            if *ty!=ScalarType::F64 { return None; }
            pending.push(*leaf);
        } else if let Some(leaf)=st.observed_f32_negations.get(&at) {
            if *ty!=ScalarType::F32 { return None; }
            pending.push(*leaf);
        } else if let Some(leaf)=st.observed_integer_negations.get(&at) {
            if !is_integer_type(ty) || st.checked_types.expressions.get(leaf)?!=ty { return None; }
            pending.push(*leaf);
        } else if let Some(leaf)=st.observed_bool_negations.get(&at) {
            if *ty!=ScalarType::Bool { return None; }
            pending.push(*leaf);
        } else if let Some(identity)=body.prepared_plain_name(at) {
            if !matches!(ty,ScalarType::Bool|ScalarType::F32|ScalarType::F64) && !is_integer_type(ty) { return None; }
            module_state |= matches!(identity,PlainNameIdentity::ModuleValue(_));
        } else if st.projected_f32_literals.contains_key(&at) {
            if *ty!=ScalarType::F32 { return None; }
        } else if st.observed_f64_literals.contains_key(&at) {
            if *ty!=ScalarType::F64 { return None; }
        } else if st.prepared_range_literals.contains_key(&at) || st.observed_bool_literals.contains_key(&at) {
            if *ty!=ScalarType::Bool && !is_integer_type(ty) { return None; }
        } else if let Some(OccurrenceNode::Place(place))=st.edges.get(&(OccurrenceParent::Expression(at),OccurrenceEdge::ExpressionPlace)) {
            if !matches!(ty,ScalarType::I32|ScalarType::F32) { return None; }
            observed_f32_array::typed_place(body,*place,ty)?;
            indexed=true;
        } else if (is_integer_type(ty) || matches!(ty,ScalarType::Bool|ScalarType::F32|ScalarType::F64)) && st.checker_direct_targets.contains_key(&at) {
            // The expression can only enter an authenticated same-module
            // scalar helper. The interpreter separately enforces a
            // read-only lane throughout the executed nested predicate.
            let signature=body.checked_call_signatures.get(&at)?;
            if !matches!(signature.outputs.outputs.as_slice(),[output] if &output.ty==ty)
                || !signature.parameters.iter().all(|p| matches!(p,ScalarType::Bool|ScalarType::F32|ScalarType::F64) || is_integer_type(p))
            { return None; }
            for (position, parameter) in signature.parameters.iter().enumerate() {
                let OccurrenceNode::Expression(arg)=st.edges.get(&(
                    OccurrenceParent::Expression(at),OccurrenceEdge::CallArgument(position)))?
                    else { return None; };
                if st.checked_types.expressions.get(arg)? != parameter { return None; }
                pending.push(*arg);
            }
        } else { return None; }
    }
    Some((*condition,indexed,module_state))
}

fn supports_observed_requirements(body:&FunctionCallSites,projection:impl Fn(bool,bool)->bool) -> bool {
    body.checker_returns_unit() && has_supported_observed_requirements(body,projection)
}

pub(super) fn has_supported_observed_requirements(body:&FunctionCallSites,projection:impl Fn(bool,bool)->bool) -> bool {
    body.arms.is_empty() && !body.structure.checker_directives.is_empty()
        && body.structure.checker_directives.keys().all(|&site|requirement_condition(body,site)
            .is_some_and(|(_,indexed,module_state)|projection(indexed,module_state)))
}

pub(super) fn supports_requirements(body:&FunctionCallSites) -> bool {
    supports_observed_requirements(body,|indexed,_|indexed)
}

pub(super) fn supports_module_state_requirements(body:&FunctionCallSites) -> bool {
    supports_observed_requirements(body,|_,module_state|module_state)
}

pub(super) fn supports_staged_requirements(body:&FunctionCallSites) -> bool {
    supports_observed_requirements(body,|indexed,module_state|indexed||module_state)
}

#[cfg(test)]
thread_local! {
    static REQUIREMENT_RESULTS: RefCell<Vec<(SourceSpan,bool)>> = const { RefCell::new(Vec::new()) };
    static CAPTURE_BEFORE_HOST: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(test)]
pub(super) fn take_requirement_results() -> Vec<(SourceSpan,bool)> {
    REQUIREMENT_RESULTS.with(|log| std::mem::take(&mut *log.borrow_mut()))
}

#[cfg(test)]
pub(super) fn capture_pre_host_row<T>(f: impl FnOnce() -> T) -> T {
    struct Exit(bool);
    impl Drop for Exit {
        fn drop(&mut self) { CAPTURE_BEFORE_HOST.with(|flag| flag.set(self.0)); }
    }
    let _exit=Exit(CAPTURE_BEFORE_HOST.with(|flag| flag.replace(true)));
    f()
}

pub(super) struct SelectedRequirement {
    pub(super) target:PreparedCallable,
    pub(super) site:OccurrenceOrdinal,
    pub(super) history:ObservedTrace,
}

#[derive(Clone,Copy,PartialEq,Eq)]
enum RangeBound { Formal(usize), Literal(OccurrenceOrdinal), Module(OccurrenceOrdinal), Machine }

#[derive(Clone,Copy,PartialEq,Eq)]
pub(super) struct RangeRank { begin:usize, finish:RangeBound, inclusive:bool, descending:bool }

/// Every self-edge must advance the same immutable finite-width formal.
/// An enclosing guard refines the distance when it is a suitable bound.
pub(super) fn advancing_range_plan(body:&FunctionCallSites,target:PreparedCallable) -> Option<RangeRank> {
    if has_callable_obligations(body) && !supports_requirements(body) { return None; }
    structural_advancing_range(body,target)
}

pub(super) fn unary_strict_literal_rank_finish(body:&FunctionCallSites,target:PreparedCallable) -> Option<BigInt> {
    let range=structural_advancing_range(body,target)?;
    if range.begin!=0 || range.inclusive || range.descending {return None;}
    match range.finish {
        RangeBound::Literal(site)=>body.structure.prepared_range_literals.get(&site).cloned(),
        RangeBound::Machine=>super::super::typecheck::integer_bounds(&body.boundary.parameters.first()?.ty)
            .map(|(_,maximum)|maximum),
        _=>None,
    }
}

pub(super) fn structural_advancing_range(body:&FunctionCallSites,target:PreparedCallable) -> Option<RangeRank> {
    let st=&body.structure;
    let ids=body.boundary.checker_parameter_bindings.as_deref()?;
    if ids.len()!=body.boundary.parameters.len() { return None; }
    let sites=st.checker_direct_targets.iter().filter_map(|(&site,&child)| (child==target).then_some(site));
    let parents=super::range_envelopes::occurrence_parents(body)?;
    let mut common:Option<RangeRank>=None;
    for backedge in sites {
        let formal=|at| match body.prepared_plain_name(at)? {
            PlainNameIdentity::Lexical(id)=>ids.iter().position(|p| p==id),
            _=>None,
        };
        let argument=|slot| match st.edges.get(&(OccurrenceParent::Expression(backedge),OccurrenceEdge::CallArgument(slot)))? {
            OccurrenceNode::Expression(at)=>Some(*at), _=>None,
        };
        let (begin,old,descending)= (0..ids.len()).find_map(|slot| {
            let arg=argument(slot)?;
            let (left,operator,right)=st.prepared_range_binary.get(&arg)
                .or_else(||st.prepared_machine_integer_binary.get(&arg))?;
            let (old,step,subtract)=match operator {
                BinaryOperator::Add|BinaryOperator::IntegerMode(crate::scalar::IntegerArithmeticKind::Add, crate::scalar::IntegerArithmeticMode::Wrapping) if formal(*left)==Some(slot)=>(*left,*right,false),
                BinaryOperator::Add|BinaryOperator::IntegerMode(crate::scalar::IntegerArithmeticKind::Add, crate::scalar::IntegerArithmeticMode::Wrapping) if formal(*right)==Some(slot)=>(*right,*left,false),
                BinaryOperator::Subtract if formal(*left)==Some(slot)=>(*left,*right,true),
                _=>return None,
            };
            let ty=&body.boundary.parameters.get(slot)?.ty;
            let delta=st.prepared_range_literals.get(&step)?;
            (is_integer_type(ty)
                && delta!=&BigInt::ZERO
                && [arg,old,step].into_iter().all(|site|st.checked_types.expressions.get(&site)==Some(ty)))
                .then_some((slot,old,(delta<&BigInt::ZERO)^subtract))
        })?;
        use crate::scalar::reference::NamedPlaceRootIdentity;
        let advancing_formal=ids.get(begin)?;
        // The next slot must advance from the invocation's original argument,
        // not from a formal that an intervening assignment or alias can reset.
        if (0..body.occurrences.len()).map(OccurrenceOrdinal).any(|at|
            matches!(body.prepared_direct_destination(at),Some(DirectDestinationIdentity::Existing(id)) if id==advancing_formal)
                || matches!(body.prepared_named_place_root(at),Some(NamedPlaceRootIdentity::Lexical(id)) if id==advancing_formal)
        ) {return None;}
        let bound=|mut condition,taken| {
            // A positive conjunction proves its left predicate before any right
            // effects. The path must actually select its true branch below.
            while let Some(cut)=body.short_circuits.get(&condition) {
                if cut.evaluate_right_when!=taken || cut.bypass==taken { return None; }
                condition=cut.left;
            }
            let (left,operation,right)=st.prepared_range_binary.get(&condition)?;
            let inclusive=match (descending,operation,taken) {
                (false,BinaryOperator::Less,true)|(false,BinaryOperator::GreaterEqual,false)
                    |(true,BinaryOperator::Greater,true)|(true,BinaryOperator::LessEqual,false)=>false,
                (false,BinaryOperator::LessEqual,true)|(false,BinaryOperator::Greater,false)
                    |(true,BinaryOperator::GreaterEqual,true)|(true,BinaryOperator::Less,false)=>true,
                _=>return None,
            };
            if formal(*left)!=formal(old) || st.checked_types.expressions.get(right)?!=&body.boundary.parameters.get(begin)?.ty { return None; }
            let finish=if let Some(slot)=formal(*right) {
                (slot!=begin && formal(argument(slot)?)==Some(slot)).then_some(RangeBound::Formal(slot))?
            } else if matches!(body.prepared_plain_name(*right),Some(PlainNameIdentity::ModuleValue(_))) {
                RangeBound::Module(*right)
            } else {
                st.prepared_range_literals.get(right)?;
                RangeBound::Literal(*right)
            };
            Some((finish,inclusive))
        };
        let mut cursor=OccurrenceParent::Expression(backedge);
        let mut verified=None;
        while cursor!=OccurrenceParent::Block(st.root) {
            let &(parent,edge)=parents.get(&cursor)?;
            if let OccurrenceParent::Expression(at)=parent {
                if matches!(edge,OccurrenceEdge::ThenBranch|OccurrenceEdge::ElseBranch) {
                    let condition=match body.conditionals.get(&at)? {
                        ConditionalRegion::Unit {condition,..} | ConditionalRegion::Value {condition,..}=>*condition,
                    };
                    if let Some((finish,inclusive))=bound(condition,edge==OccurrenceEdge::ThenBranch) {
                        verified=Some(RangeRank {begin,finish,inclusive,descending});
                        break;
                    }
                }
            }
            cursor=parent;
        }
        // Other guards (for example a geometric point reaching a
        // floating-path endpoint) need not restate the machine bound.
        // Runtime transfer still checks exact non-wrapping advancement.
        let machine=RangeRank {begin,finish:RangeBound::Machine,inclusive:false,descending};
        let verified=verified.unwrap_or(machine);
        if let Some(prior)=common {
            if prior.begin!=begin || prior.descending!=descending { return None; }
            common=Some(if prior==verified {verified}else{machine});
        } else { common=Some(verified); }
    }
    common
}

/// A directly recursive Bool provider may consume a currently observed
/// module counter. Every prepared self-edge must lie in the negative arm of
/// an actual upper-bound comparison. The concrete rank is checked at every
/// executed edge, so a missing counter value or unobserved write cannot
/// admit recursion. This is not a guessed syntactic effect certificate.
struct ModuleCounterRank {
    counter: SourceSpan,
    limit: SourceSpan,
    reserve: i32,
}

impl ModuleCounterRank {
    fn plan(body:&FunctionCallSites,target:PreparedCallable,owner:&SourceIdentity) -> Option<Self> {
        if body.boundary.results.len()!=1 || body.boundary.results.first()?.ty!=ScalarType::Bool { return None; }
        let st=&body.structure;
        let mut self_sites=st.checker_direct_targets.iter().filter_map(|(&site,&child)| (child==target).then_some(site)).peekable();
        self_sites.peek()?;
        let parents=super::range_envelopes::occurrence_parents(body)?;
        let state=|at| match body.prepared_plain_name(at)? {
            PlainNameIdentity::ModuleValue(declaration)
                if &declaration.source==owner && st.checked_types.expressions.get(&at)==Some(&ScalarType::I32)=>Some(declaration),
            _=>None,
        };
        let bound=|condition| {
            let (left,BinaryOperator::Greater,right)=st.prepared_range_binary.get(&condition)? else { return None; };
            let counter=state(*left)?;
            let (limit,BinaryOperator::Subtract,reserve)=st.prepared_range_binary.get(right)? else { return None; };
            let limit=state(*limit)?;
            let reserve=i32::try_from(st.prepared_range_literals.get(reserve)?).ok()?;
            if counter==limit || reserve<0 || st.checked_types.expressions.get(right)!=Some(&ScalarType::I32) { return None; }
            Some(Self {counter:counter.clone(),limit:limit.clone(),reserve})
        };
        let mut overall:Option<Self>=None;
        for site in self_sites {
            let mut cursor=OccurrenceParent::Expression(site);
            let mut here=None;
            while cursor!=OccurrenceParent::Block(st.root) {
                let &(parent,edge)=parents.get(&cursor)?;
                if let (OccurrenceParent::Expression(at),OccurrenceEdge::ElseBranch)=(parent,edge) {
                    if let Some(ConditionalRegion::Value {condition,..})=body.conditionals.get(&at) {
                        if let Some(rank)=bound(*condition) { here=Some(rank); break; }
                    }
                }
                cursor=parent;
            }
            let here=here?;
            if let Some(previous)=&overall {
                if previous.counter!=here.counter || previous.limit!=here.limit || previous.reserve!=here.reserve { return None; }
            } else { overall=Some(here); }
        }
        overall
    }

    fn observed(&self,storage:&ProjectedStorage)->Option<(i32,i32)> {
        let counter=rank_value(&storage.observed_atom(&self.counter)?)?;
        let bound=rank_value(&storage.observed_atom(&self.limit)?)?.checked_sub(self.reserve)?;
        Some((counter,bound))
    }

    fn decreases(&self,entry:Option<(i32,i32)>,storage:&ProjectedStorage)->Option<()> {
        let (before,bound)=entry?;
        let (after,new_bound)=self.observed(storage)?;
        (before<=bound && bound==new_bound && after>before).then_some(())
    }
}

/// A finite boolean-valued nominal field vector can be a progress witness
/// even when the recursive function has no integer argument, as in a
/// worklist that closes one item per expansion. Select only an authentic
/// typed destination written by this frame; neither its name nor the RHS
/// is a substitute for reading exact values and checking rank decrease.
struct FieldPopulationRank {
    declaration: SourceSpan,
    field: super::super::ScalarStructFieldId,
    extent: u64,
}

#[derive(Clone,Copy,Default)]
struct FieldPopulation {
    zeros:u64,
    nonbinary:u64,
}

impl FieldPopulation {
    fn push(&mut self,value:i32)->Option<()> {
        if value==0 {self.zeros=self.zeros.checked_add(1)?;}
        else if value!=1 {self.nonbinary=self.nonbinary.checked_add(1)?;}
        Some(())
    }

    fn update(&mut self,old:i32,value:i32)->Option<()> {
        if old==0 {self.zeros=self.zeros.checked_sub(1)?;}
        else if old!=1 {self.nonbinary=self.nonbinary.checked_sub(1)?;}
        self.push(value)
    }

    fn rank(&self)->Option<u64> {
        (self.nonbinary==0).then_some(self.zeros)
    }
}

// Local to one transaction. Detached callers never inherit a ranking
// cache, and whole aggregate replacement cannot occur in this scalar VM.
type FieldPopulations=HashMap<SourceSpan,BTreeMap<super::super::ScalarStructFieldId,Option<FieldPopulation>>>;

impl FieldPopulationRank {
    fn plan(body:&FunctionCallSites,target:PreparedCallable,owner:&SourceIdentity)->Option<Self> {
        if !body.checker_returns_unit() { return None; }
        let mut self_edges=body.structure.checker_direct_targets.values().filter(|&&child|child==target);
        self_edges.next()?;
        if self_edges.next().is_some() {return None;}
        let mut rank:Option<Self>=None;
        for assignment in body.assignments.values() {
            let [rhs]=assignment.rhs_evaluations().as_slice() else {continue;};
            let [destination]=assignment.destinations().as_slice() else {continue;};
            if body.structure.prepared_range_literals.get(&rhs.expression)!=Some(&BigInt::from(1))
                || !matches!(&destination.replacement,AssignmentReplacement::Resolved(ScalarType::I32))
            {continue;}
            let Some(place)=Place::indexed(body,destination.destination,&ScalarType::I32,owner) else {continue;};
            let (Some(field),[(_,extent)])=(place.field,place.selectors.as_slice()) else {continue;};
            if rank.as_ref().is_some_and(|prior|prior.declaration!=place.declaration||prior.field!=field||prior.extent!=*extent)
            {return None;}
            rank=Some(Self {declaration:place.declaration,field,extent:*extent});
        }
        rank
    }

    fn initial_population(&self, storage:&ProjectedStorage,
        read:&impl Fn(&ProjectedStorage,&super::super::checker_flow::ObservedNominalCell,&ScalarType)->Option<(ExactValue,usize)>,
        work:&mut usize,
    )->Option<FieldPopulation> {
        use super::super::checker_flow::ObservedNominalCell;
        let mut population=FieldPopulation::default();
        for index in 0..self.extent {
            let cell=ObservedNominalCell {
                cell:observed_f32_array::Cell {declaration:self.declaration.clone(),indices:Box::new([index])},
                structure:self.field.structure.clone(),field:self.field.index,
            };
            let (value,cost)=read(storage,&cell,&ScalarType::I32)?;
            charge_call_work(work,cost)?;
            population.push(rank_value(&value)?)?;
        }
        Some(population)
    }

    fn track(&self,populations:&mut FieldPopulations,storage:&ProjectedStorage,
        read:&impl Fn(&ProjectedStorage,&super::super::checker_flow::ObservedNominalCell,&ScalarType)->Option<(ExactValue,usize)>,
        work:&mut usize,
    )->Option<u64> {
        let counts=populations.entry(self.declaration.clone()).or_default().entry(self.field.clone()).or_default();
        // A prior read may have failed before the caller initialized all
        // cells. Cache exact populations, not the previous lack of proof.
        if counts.is_none() {*counts=self.initial_population(storage,read,work);}
        counts.as_ref()?.rank()
    }
}

impl RangeRank {
    fn decreases(self, slots:&HashMap<ReferenceBindingId,ExactValue>,ids:&[ReferenceBindingId],
        args:&[ExactValue],body:&FunctionCallSites,storage:&ProjectedStorage) -> Option<()> {
        let ty=&body.boundary.parameters.get(self.begin)?.ty;
        fn integer<'value>(value:&'value ExactValue,expected:&ScalarType) -> Option<&'value BigInt> {
            let ExactValue::Integer(actual,value)=value else {return None;};
            (actual==expected).then_some(value)
        }
        let begin=integer(slots.get(ids.get(self.begin)?)?,ty)?;
        let next=integer(args.get(self.begin)?,ty)?;
        // The original typed operation supplied the successor. Global
        // well-foundedness is strict order in its finite type; no
        // signed host-width distance or clone is needed.
        let toward_bound=|from:&BigInt,to:&BigInt| if self.descending {to<from}else{to>from};
        if !toward_bound(begin,next) {return None;}
        let inside=|bound:&BigInt| toward_bound(begin,bound) || (self.inclusive && begin==bound);
        match self.finish {
            RangeBound::Machine=>Some(()),
            RangeBound::Formal(slot)=>{
                let bound=integer(slots.get(ids.get(slot)?)?,ty)?;
                (bound==integer(args.get(slot)?,ty)? && inside(bound)).then_some(())
            }
            RangeBound::Literal(site)=>inside(body.structure.prepared_range_literals.get(&site)?).then_some(()),
            RangeBound::Module(site)=>{
                let PlainNameIdentity::ModuleValue(source)=body.prepared_plain_name(site)? else {return None;};
                inside(integer(&storage.observed_atom(source)?,ty)?).then_some(())
            }
        }
    }
}

/// The common Unit cursor keeps its established lane for ordinary scopes.
/// A mixed, directly prepared Unit with a nested U16 store needs this
/// state-returning runner. The store itself is checked again on execution.
pub(super) fn needs_unit_runner(body:&FunctionCallSites) -> bool {
    if !body.checker_returns_unit() || has_callable_obligations(body) { return false; }
    let parameters=&body.boundary.parameters;
    parameters.iter().any(|p| p.ty==ScalarType::I32)
        && parameters.iter().any(|p| p.ty==ScalarType::F32)
        && parameters.iter().all(|p| matches!(p.ty,ScalarType::I32|ScalarType::F32))
        && body.assignments.values().any(|group| group.destinations().any(|destination|
            matches!(destination.replacement,AssignmentReplacement::Resolved(ScalarType::U16))
                && observed_f32_array::typed_place(body,destination.destination,&ScalarType::U16).is_some()))
}

/// Restrict new recursive entries to a prepared chain with completed-owner
/// storage: a U16 provider handoff or an authenticated F32 backing write.
/// A syntactic edge is not an execution fact; the cursor checks each call.
pub(super) fn qualified_store_reachable(project:&ScalarProject,calls:&ProjectCallSiteResults,start:PreparedCallable,
    visits:&[InitializationVisit], completed_local_f32:bool) -> bool {
    let mut seen=HashSet::new();
    let mut pending=vec![start];
    while let Some(target)=pending.pop() {
        if !seen.insert(target) { continue; }
        let Some(body)=calls.function_body(target.0,target.1,None) else { continue; };
        if completed_local_f32 && target.0==start.0 && body.assignments.values().any(|group|
            group.destinations().any(|destination|
                matches!(destination.replacement,AssignmentReplacement::Resolved(ScalarType::F32))
                    && observed_f32_array::typed_place(body,destination.destination,&ScalarType::F32).is_some())) {
            return true;
        }
        for (&site,&child) in &body.structure.checker_direct_targets {
            if child==target { continue; }
            let Some(signature)=body.checked_call_signatures.get(&site) else { continue; };
            if !matches!(signature.outputs.outputs.as_slice(),[out] if out.ty==ScalarType::Unit)
                || authenticate_prepared_direct_edge(project,calls,target.0,body,site,signature)!=Some(child) {
                continue;
            }
            if child.0==start.0 {
                pending.push(child);
                continue;
            }
            let Some(from)=project.modules.get(target.0) else { continue; };
            let Some(to)=project.modules.get(child.0) else { continue; };
            if completed_namespace_owner(&from.source,&to.source,child.0,Some(visits))
                && calls.function_body(child.0,child.1,None).is_some_and(needs_unit_runner) { return true; }
        }
    }
    false
}

/// Positive dispatch authority for a wrapper with an exact same-owner
/// observed requirement below it. This neither asserts that another route
/// is absent nor describes any call result: the cursor still has to reach
/// and execute each typed instruction, or stop on its actual frontier.
pub(super) fn has_nested_observed_authored_call(project:&ScalarProject,calls:&ProjectCallSiteResults,
    start:PreparedCallable) -> bool {
    let Some((_,root,ScalarType::Unit))=direct_symbol(project,calls,start) else { return false; };
    if has_callable_obligations(root) || !root.boundary.parameters.iter().all(|p|p.ty==ScalarType::I32) {
        return false;
    }
    let mut seen=HashSet::new();
    let mut pending=vec![start];
    while let Some(target)=pending.pop() {
        if !seen.insert(target) { continue; }
        let Some((_,body,ScalarType::Unit))=direct_symbol(project,calls,target) else { continue; };
        if target!=start && supports_staged_requirements(body) { return true; }
        if has_callable_obligations(body) { continue; }
        for (&site,&child) in &body.structure.checker_direct_targets {
            if child.0!=start.0 || child==target { continue; }
            let Some(signature)=body.checked_call_signatures.get(&site) else {continue;};
            if matches!(signature.outputs.outputs.as_slice(),[out] if out.ty==ScalarType::Unit)
                && authenticate_prepared_direct_edge(project,calls,target.0,body,site,signature)==Some(child)
            { pending.push(child); }
        }
    }
    false
}

/// A locally entered provider with typed direct scalar or nominal field effects
/// and no opaque or authored exit. Exact completed namespace calls are part
/// of the same known row. This only admits dispatch: writes, guards and
/// terminating edges must still execute.
pub(super) fn closed_local_observed_store_route(project:&ScalarProject,calls:&ProjectCallSiteResults,
    start:PreparedCallable, visits:&[InitializationVisit]) -> Option<()> {
    let (_,root,returned)=direct_symbol(project,calls,start)?;
    if returned!=ScalarType::Unit || root.boundary.parameters.iter()
        .any(|p| !is_integer_type(&p.ty) && p.ty != ScalarType::F32)
    { return None; }
    let owner=&project.modules.get(start.0)?.source;
    let mut seen=HashSet::new();
    let mut pending=vec![start];
    let mut writes=false;
    while let Some(target)=pending.pop() {
        if !seen.insert(target) { continue; }
        let (_,body,_)=direct_symbol(project,calls,target)?;
        if has_callable_obligations(body) || !body.allocation_length_call_targets.is_empty()
            || body.structure.blocks.iter().any(|block| block.unsafe_context)
            || !body.structure.prepared_callable_value_uses.is_empty()
        { return None; }
        // The scalar VM cannot replace a whole nominal value. Let the
        // projected aggregate evaluator retain its transactional field path
        // rather than choosing this provider based on another scalar write.
        if body.assignments.values().any(|group|group.destinations().any(|destination|
            matches!(&destination.replacement,AssignmentReplacement::Resolved(ScalarType::Struct(_)))
        )) { return None; }
        if !writes {
            let body_owner = &project.modules.get(target.0)?.source;
            writes = body_owner==owner && body.assignments.values().any(|group| group.destinations().any(|destination| {
                let AssignmentReplacement::Resolved(ty)=&destination.replacement else { return false; };
                observed_scalar_storage_type(ty) && match body.prepared_direct_destination(destination.destination) {
                    Some(DirectDestinationIdentity::Module(declaration)) => &declaration.source==owner,
                    None if body.structure.projected_place_fields.contains_key(&destination.destination) =>
                        // The existing float projection already handles
                        // one-dimensional F32 fields and reuses its math cache.
                        Place::indexed(body,destination.destination,ty,owner).is_some_and(|place|
                            place.field.is_some() && (ty!=&ScalarType::F32 || place.selectors.len()!=1)),
                    _=>false,
                }
            }));
        }
        for call in &body.call_occurrences {
            let site=call.ordinal;
            match body.resolved_call_site(site)?.target {
                ResolvedCallTarget::Core(_) => {}
                ResolvedCallTarget::ModuleCallable {..} => {
                    let signature=body.checked_call_signatures.get(&site)?;
                    let child=authenticate_prepared_direct_edge(project,calls,target.0,body,site,signature)?;
                    if child.0!=target.0 && !completed_namespace_owner(&project.modules.get(target.0)?.source,
                        &project.modules.get(child.0)?.source,child.0,Some(visits)) { return None; }
                    pending.push(child);
                }
                _=>return None,
            }
        }
    }
    writes.then_some(())
}

fn observed_scalar_storage_type(ty: &ScalarType) -> bool {
    matches!(ty,ScalarType::Bool | ScalarType::F32 | ScalarType::F64) || is_integer_type(ty)
}

/// A reached prepared expression, not an executed foreign operation.
/// The pure operand prefix is known on this row; foreign effects and
/// results are not modeled and cannot produce a continuation row.
#[derive(Debug, PartialEq)]
pub(super) struct PendingExternalCall {
    pub(super) entry: SourceSpan,
    pub(super) import: ForeignImportOrigin,
    pub(super) call: SourceSpan,
    pub(super) declaration: SourceSpan,
    pub(super) signature: CheckedCallSignature,
    pub(super) invocation: Vec<SourceSpan>,
    pub(super) argument_sites: Vec<SourceSpan>,
    pub(super) operand_prefix: Vec<ForeignOperand>,
    // Diagnostic-only observation of the model before the host starts.
    // Never returned as a continuation or written into caller state.
    #[cfg(test)]
    pub(super) pre_host_observation: Option<ProjectedStorage>,
    // Actual requirements proved on this single observed prefix. These are
    // not entry summaries and say nothing about post-call state.
    pub(super) verified_prefix: VerifiedRequirePrefix,
}

#[derive(Debug, Default, Eq, PartialEq, Hash)]
pub(super) struct VerifiedRequirePrefix {
    owners: BTreeMap<usize, SourceIdentity>,
    // Repeated evaluations are distinct events; do not deduplicate them.
    events: Vec<(usize, ByteSpan)>,
}

impl VerifiedRequirePrefix {
    fn seal(project: &ScalarProject, events: Vec<(usize, ByteSpan)>) -> Option<Self> {
        let mut owners = BTreeMap::new();
        for &(owner, _) in &events {
            if let std::collections::btree_map::Entry::Vacant(slot) = owners.entry(owner) {
                slot.insert(project.modules.get(owner)?.source.clone());
            }
        }
        Some(Self { owners, events })
    }

    pub(super) fn ranges_in<'a>(&'a self,source:&'a SourceIdentity)->impl Iterator<Item=ByteSpan>+'a {
        self.events.iter().filter_map(move|(owner,range)|(&self.owners[owner]==source).then_some(*range))
    }

    #[cfg(test)]
    pub(super) fn spans(&self) -> impl Iterator<Item = SourceSpan> + '_ {
        self.events.iter().map(|(owner, range)| SourceSpan::new(self.owners[owner].clone(), *range))
    }
}

/// Source linkage identifies an imported declaration, not any host body.
#[derive(Debug, PartialEq)]
pub(super) struct ForeignImportOrigin {
    pub(super) kind: String,
    pub(super) namespace: String,
    pub(super) symbol: String,
    pub(super) unsafe_marker: bool,
}

fn authenticate_foreign_import(project:&ScalarProject, source:&SourceIdentity, name:ByteSpan,
    signature:&CheckedCallSignature) -> Option<ForeignImportOrigin> {
    let module=project.modules.iter().find(|module| &module.source==source)?;
    let mut matches=module.items.iter().filter_map(|item| {
        let ScalarItem::Extern(group)=item else {return None;};
        Some(group.functions.iter().filter_map(move |member|
            (member.name_span==name).then_some((group,member))))
    }).flatten();
    let (group,member)=matches.next()?;
    if matches.next().is_some() {return None;}
    let super::super::ScalarExternModule::Valid(namespace)=&group.actual_module else {return None;};
    let ScalarType::Callable {parameters,outputs}=&member.signature else {return None;};
    if parameters.len()!=signature.parameters.len() || outputs.outputs.len()!=signature.outputs.outputs.len()
        || !parameters.iter().zip(&signature.parameters).all(|(a,b)|super::super::scalar_type_equal(a,b))
        || !outputs.outputs.iter().zip(&signature.outputs.outputs)
            .all(|(a,b)|super::super::scalar_type_equal(&a.ty,&b.ty))
    {return None;}
    Some(ForeignImportOrigin { kind:group.kind.clone(),namespace:namespace.clone(),
        symbol:member.name.clone(),unsafe_marker:member.unsafe_marker })
}

/// A proved value before the host call. An address is only a symbolic
/// allocation and element; it has no numeric address or memory contents.
#[derive(Debug, PartialEq)]
pub(super) enum ForeignOperand {
    Integer(ScalarType, BigInt),
    ArrayAddress(observed_f32_array::Cell),
}

// This projection is deliberately pure: unlike the ordinary interpreter it
// cannot execute calls, change storage, or bypass an earlier unknown operand.
fn foreign_integer(
    body: &FunctionCallSites, root: OccurrenceOrdinal, frame: &Activation,
    storage: &ProjectedStorage, owner: &SourceIdentity,
) -> Option<ExactValue> {
    enum Step { Read(OccurrenceOrdinal), Binary(BinaryOperator, ScalarType), Negate(ScalarType) }
    let st = &body.structure;
    let mut pending = vec![Step::Read(root)];
    let mut values = Vec::new();
    while let Some(step) = pending.pop() {
        match step {
            Step::Read(at) => {
                let ty = st.checked_types.expressions.get(&at)?;
                if st.checker_contextual_occurrences.contains(&at) { return None; }
                if let Some(literal) = st.prepared_range_literals.get(&at) {
                    if !integer_literal_fits_type(literal, ty) { return None; }
                    values.push(ExactValue::Integer(ty.clone(), literal.clone()));
                } else if let Some(name) = body.prepared_plain_name(at) {
                    let value = match name {
                        PlainNameIdentity::Lexical(id) => frame.slots.get(id)?.clone(),
                        PlainNameIdentity::ModuleValue(decl) if &decl.source == owner => storage.observed_atom(decl)?,
                        _ => return None,
                    };
                    if !matches!(&value, ExactValue::Integer(t,_) if t == ty) { return None; }
                    values.push(value);
                } else if let Some((l,op,r)) = st.prepared_range_binary.get(&at).or_else(|| st.prepared_machine_integer_binary.get(&at)) {
                    pending.extend([Step::Binary(op.clone(),ty.clone()), Step::Read(*r), Step::Read(*l)]);
                } else if let Some(child) = st.observed_integer_negations.get(&at) {
                    pending.extend([Step::Negate(ty.clone()), Step::Read(*child)]);
                } else { return None; }
            }
            Step::Binary(op, ty) => {
                let right=values.pop()?;
                let result=ordinary_binary(&op,values.pop()?,right)?;
                if !matches!(&result,ExactValue::Integer(t,_) if *t==ty) { return None; }
                values.push(result);
            }
            Step::Negate(ty) => {
                let ExactValue::Integer(t, value)=values.pop()? else {return None;};
                let value= -value;
                if t!=ty || !integer_literal_fits_type(&value,&ty) {return None;}
                values.push(ExactValue::Integer(ty,value));
            }
        }
    }
    values.pop().filter(|_|values.is_empty())
}

fn foreign_operand(
    body: &FunctionCallSites, at: OccurrenceOrdinal, frame:&Activation,
    storage:&ProjectedStorage, owner:&SourceIdentity,
) -> Option<ForeignOperand> {
    let st=&body.structure;
    let Some(ResolvedCallTarget::Core(super::super::CoreOperationId::PointerCast))=body.resolved_call_site(at).map(|site|&site.target) else {
        let ExactValue::Integer(ty,value)=foreign_integer(body,at,frame,storage,owner)? else {return None;};
        return Some(ForeignOperand::Integer(ty,value));
    };
    let cast=body.checked_call_signatures.get(&at)?;
    if cast.overload.is_some() || cast.overload_origin.is_some() {return None;}
    let [ScalarType::RawPointer(element)]=cast.parameters.as_slice() else {return None;};
    let [out]=cast.outputs.outputs.as_slice() else {return None;};
    if !matches!(&out.ty,ScalarType::RawPointer(_)) || st.checked_types.expressions.get(&at)?!=&out.ty {return None;}
    let OccurrenceNode::Expression(arg)=*st.edges.get(&(OccurrenceParent::Expression(at),OccurrenceEdge::CallArgument(0)))? else {return None;};
    if !st.checker_raw_addresses.contains(&arg) || st.checked_types.expressions.get(&arg)?!=&cast.parameters[0] {return None;}
    let OccurrenceNode::Place(place)=*st.edges.get(&(OccurrenceParent::Expression(arg),OccurrenceEdge::ExpressionPlace))? else {return None;};
    let place=Place::indexed(body,place,element,owner)?;
    if place.field.is_some() || !storage.has_observed_aggregate(&place.declaration) {return None;}
    let indices=place.selectors.iter().rev().map(|(index,_)|foreign_integer(body,*index,frame,storage,owner)).collect::<Option<Vec<_>>>()?;
    Some(ForeignOperand::ArrayAddress(place.cell(indices)?))
}

fn pending_external_call(
    project:&ScalarProject, entry:(PreparedCallable,ByteSpan), body: &FunctionCallSites, owner: &SourceIdentity,
    block: BlockOrdinal, frame: &Activation, storage: &ProjectedStorage,
) -> Option<PendingExternalCall> {
    let region = body.structure.blocks.get(block.0)?;
    let [item] = region.items.as_slice() else { return None; };
    if !region.unsafe_context { return None; }
    let BlockItemKind::Evaluation { expression } = item.kind else { return None; };
    let ResolvedCallTarget::ExternCallable { source, declaration_span } =
        &body.resolved_call_site(expression)?.target else { return None; };
    let signature = body.checked_call_signatures.get(&expression)?;
    if signature.overload.is_some() || signature.overload_origin.is_some() { return None; }
    let import=authenticate_foreign_import(project,source,*declaration_span,signature)?;
    let mut operand_prefix = Vec::new();
    let argument_sites = signature.parameters.iter().enumerate().map(|(slot, ty)| {
        let OccurrenceNode::Expression(at) = body.structure.edges.get(&(
            OccurrenceParent::Expression(expression), OccurrenceEdge::CallArgument(slot),
        ))? else { return None; };
        if !super::super::scalar_type_equal(body.structure.checked_types.expressions.get(at)?, ty) {
            return None;
        }
        if operand_prefix.len()==slot {
            if let Some(value)=foreign_operand(body,*at,frame,storage,owner) {operand_prefix.push(value);}
        }
        Some(SourceSpan::new(owner.clone(), body.occurrences.get(at.0)?.span))
    }).collect::<Option<Vec<_>>>()?;
    Some(PendingExternalCall {
        entry:SourceSpan::new(project.modules.get(entry.0.0)?.source.clone(),entry.1), import,
        call: SourceSpan::new(owner.clone(), body.occurrences.get(expression.0)?.span),
        declaration: SourceSpan::new(source.clone(), *declaration_span),
        signature: signature.clone(),
        invocation: Vec::new(),
        argument_sites, operand_prefix,
        #[cfg(test)]
        pre_host_observation: CAPTURE_BEFORE_HOST.with(|flag| flag.get()).then(|| storage.clone()),
        verified_prefix: VerifiedRequirePrefix::default(),
    })
}

/// Outcome of this concrete activation prefix only. A false require is
/// already decided even when ordered whole-root selection is not. It
/// never supplies a return value, a writeback, or an admitted diagnostic.
#[derive(Debug, PartialEq)]
pub(super) enum ProviderStop {
    External(PendingExternalCall),
    RefutedRow {
        directive: SourceSpan,
        invocation: Vec<SourceSpan>,
        verified_prefix: VerifiedRequirePrefix,
    },
}

#[derive(PartialEq,Eq)]
struct ReadonlyValueKey { arguments:Vec<ExactValue>, reads:Vec<ExactValue> }

#[derive(Default)]
pub(super) struct Dispatch<'a> {
    stop: Option<ProviderStop>,
    collect_completed_refutations: bool,
    completed_refutations: Vec<SelectedRequirement>,
    collect_concrete_startup: bool,
    actual_entries: Option<Vec<PreparedCallable>>,
    completed_concrete_startup: Option<ConcreteStartup>,
    declarations:HashMap<PreparedCallable,(&'a ScalarFunction,&'a FunctionCallSites,ScalarType)>,
    pure_plans:HashMap<PreparedCallable,Option<ordered_float_prefix::ReadonlyValuePlan>>,
    latest_pure:HashMap<PreparedCallable,(ReadonlyValueKey,ExactValue,Option<Rc<ObservedTrace>>)>,
    #[cfg(test)]
    readonly_hits:usize,
    range_ranks:HashMap<PreparedCallable,Option<RangeRank>>,
    counter_ranks:HashMap<PreparedCallable,Option<ModuleCounterRank>>,
    field_population_ranks:HashMap<PreparedCallable,Option<FieldPopulationRank>>,
    requirement_conditions:HashMap<(PreparedCallable,OccurrenceOrdinal),Option<OccurrenceOrdinal>>,
}

/// A completed single actual startup activation. The occurrence list
/// stays in execution order and needs no copied history per refutation.
#[derive(Default)]
pub(super) struct ConcreteStartup {
    pub(super) reached: HashSet<PreparedCallable>,
    pub(super) refuted: Vec<(PreparedCallable,OccurrenceOrdinal)>,
}

impl Dispatch<'_> {
    pub(super) fn record_actual_entries(&mut self) {
        self.actual_entries = Some(Vec::new());
    }
    pub(super) fn take_actual_entries(&mut self) -> impl Iterator<Item=PreparedCallable> {
        self.actual_entries.take().into_iter().flatten()
    }
    pub(super) fn collect_concrete_startup(&mut self) {
        self.collect_concrete_startup = true;
    }

    pub(super) fn take_concrete_startup(&mut self) -> Option<ConcreteStartup> {
        self.completed_concrete_startup.take()
    }
    #[cfg(test)]
    pub(super) fn readonly_memo_evidence(&self,target:PreparedCallable)->Option<(usize,&[ExactValue],&ExactValue)> {
        let (key,value,_)=self.latest_pure.get(&target)?;
        Some((self.readonly_hits,&key.reads,value))
    }

    /// Opt into collecting authored false checks on a fully interpreted
    /// activation. A later unsupported step publishes no partial batch.
    pub(super) fn collect_completed_refutations(&mut self) {
        self.collect_completed_refutations = true;
    }

    pub(super) fn take_completed_refutations(&mut self) -> Vec<SelectedRequirement> {
        std::mem::take(&mut self.completed_refutations)
    }

    pub(super) fn take_stop(&mut self) -> Option<ProviderStop> {
        self.stop.take()
    }
}

/// This is capability selection only. The actual call still needs a current,
/// compiler-owned row and every executed location must be authenticated.
pub(super) fn has_nominal_integer_store(body:&FunctionCallSites,owner:&SourceIdentity)->bool {
    body.assignments.values().any(|group|group.destinations().any(|destination|
        matches!(&destination.replacement,AssignmentReplacement::Resolved(ty)
            if matches!(ty,ScalarType::I32|ScalarType::U8)
                && Place::indexed(body,destination.destination,ty,owner).is_some_and(|place|place.field.is_some()))))
}

/// Find the prepared direct-call paths that can execute a nominal store in
/// this owner. This selects an evaluator, never a proof root or a reason to
/// assume an edge is taken. Reverse closure scans each local edge once so
/// every wider call in the observed startup can share the same decision.
pub(super) fn local_nominal_store_routes(
    project:&ScalarProject,calls:&ProjectCallSiteResults,owner:usize,
) -> Option<HashSet<PreparedCallable>> {
    let module=project.modules.get(owner)?;
    let mut incoming=HashMap::<_,Vec<_>>::new();
    let mut covered=HashSet::new();
    let mut pending=Vec::new();
    for (item,declaration) in module.items.iter().enumerate() {
        if !matches!(declaration,ScalarItem::Function(_)) { continue; }
        let Some(body)=calls.function_body(owner,item,None) else { continue; };
        let target=(owner,item);
        if has_nominal_integer_store(body,&module.source) {
            covered.insert(target);
            pending.push(target);
        }
        for (&site,&child) in &body.structure.checker_direct_targets {
            if child.0!=owner { continue; }
            let Some(signature)=body.checked_call_signatures.get(&site) else { continue; };
            if authenticate_prepared_direct_edge(project,calls,owner,body,site,signature)==Some(child) {
                incoming.entry(child).or_default().push(target);
            }
        }
    }
    while let Some(target)=pending.pop() {
        for parent in incoming.remove(&target).unwrap_or_default() {
            if covered.insert(parent) { pending.push(parent); }
        }
    }
    Some(covered)
}

pub(super) fn run<'a>(
    project:&'a ScalarProject,calls:&'a ProjectCallSiteResults,target:PreparedCallable,args:Vec<ExactValue>,
    caller_storage:&mut ProjectedStorage, trace:bool,dispatch:&mut Dispatch<'a>,
    ranges:&HashMap<PreparedCallable,RangeRank>, visits:&[InitializationVisit], allow_single_failure:bool, reached_requirement:&std::cell::Cell<bool>,
    read_array:impl Fn(&ProjectedStorage,&observed_f32_array::Cell,&ScalarType)->Option<(ExactValue,usize)>,
    read_nominal_backing:impl Fn(&ProjectedStorage,&super::super::checker_flow::ObservedNominalCell,&ScalarType)->Option<(ExactValue,usize)>,
) -> Option<(Option<ExactValue>,Option<ObservedTrace>,usize,Option<SelectedRequirement>)> {
    // Keep each activation transactional. No partial state escapes if a
    // later operation is unsupported or a selected requirement stops it.
    dispatch.stop = None;
    dispatch.completed_refutations.clear();
    let collect_completed = std::mem::take(&mut dispatch.collect_completed_refutations);
    let mut refutations = Vec::new();
    dispatch.completed_concrete_startup = None;
    let mut concrete = std::mem::take(&mut dispatch.collect_concrete_startup).then(ConcreteStartup::default);
    if let Some(batch)=&mut concrete { batch.reached.insert(target); }
    if let Some(entries)=&mut dispatch.actual_entries { entries.push(target); }
    let mut next_storage=caller_storage.clone();
    let storage=&mut next_storage;
    let mut active=HashSet::new();
    let mut latest_segment=HashMap::<PreparedCallable,(Rc<ObservedTrace>,usize)>::new();
    let mut values=Vec::new();
    let mut stack=Vec::<Activation>::new();
    let mut tasks=Vec::new();
    let mut work=0usize;
    let mut verified_prefix = Vec::new();
    let mut field_populations=FieldPopulations::new();
    let mut evaluating_requirement = false;
    let mut traces=trace.then(|| vec![Vec::new()]);
    let mut segments=Vec::new();
    let get_symbol=|table:&mut HashMap<_,_>,target| -> Option<_> {
        use std::collections::hash_map::Entry;
        match table.entry(target) {
            Entry::Vacant(slot)=>Some(slot.insert(direct_symbol(project,calls,target)?).clone()),
            Entry::Occupied(slot)=>Some(slot.get().clone()),
        }
    };
    fn enter(body:&FunctionCallSites,target:PreparedCallable,args:Vec<ExactValue>,rank:Option<usize>,counter_entry:Option<(i32,i32)>,field_rank_entry:Option<u64>,value_base:usize,entered_at:Option<SourceSpan>) -> Option<Activation> {
        let ids=body.boundary.checker_parameter_bindings.as_ref()?;
        if ids.len()!=args.len() || args.len()!=body.boundary.parameters.len()
            || !body.boundary.parameters.iter().map(|p| p.ty.clone()).eq(args.iter().map(ExactValue::ty))
        { return None; }
        Some(Activation { target, slots:ids.iter().cloned().zip(args).collect(),rank,counter_entry,field_rank_entry,value_base,entered_at })
    }
    let (entry_function,body,ret)=get_symbol(&mut dispatch.declarations,target)?;
    let entry=(target,entry_function.name_span);
    let counter_entry=dispatch.counter_ranks.entry(target).or_insert_with(||
        ModuleCounterRank::plan(body,target,&project.modules[target.0].source)).as_ref().and_then(|rank|rank.observed(storage));
    let field_rank_entry=dispatch.field_population_ranks.entry(target).or_insert_with(||
        FieldPopulationRank::plan(body,target,&project.modules[target.0].source))
        .as_ref().and_then(|rank|rank.track(&mut field_populations,storage,&read_nominal_backing,&mut work));
    stack.push(enter(body,target,args,None,counter_entry,field_rank_entry,0,None)?);
    active.insert(target);
    let output=if ret==ScalarType::Unit { Output::Unit } else { Output::Scalar };
    tasks.extend([Task::Finish(None,ret),Task::Block(body.structure.root,0,output)]);
    while let Some(task)=tasks.pop() {
        charge_call_work(&mut work,1)?;
        let frame=stack.last_mut()?;
        let (function,body,_) = get_symbol(&mut dispatch.declarations,frame.target)?;
        let owner=&project.modules.get(frame.target.0)?.source;
        let st=&body.structure;
        let edge=|at,edge| match st.edges.get(&(OccurrenceParent::Expression(at),edge))? {
            OccurrenceNode::Expression(found)=>Some(*found),
            _=>None,
        };
        let span=|at:OccurrenceOrdinal| Some(SourceSpan::new(owner.clone(),body.occurrences.get(at.0)?.span));
        match task {
            Task::Block(block,index,output) => {
                let region=st.blocks.get(block.0)?;
                if region.unsafe_context { return None; }
                let Some(item)=region.items.get(index) else {
                    if !matches!(output,Output::Unit) { return None; }
                    values.push(ResultValue::Unit);
                    continue;
                };
                if let BlockItemKind::FinalOutput(slot)=item.kind {
                    if !matches!(output,Output::Scalar) || slot.output!=0 || index+1!=region.items.len() { return None; }
                    tasks.push(Task::Eval(slot.expression));
                    continue;
                }
                tasks.push(Task::Block(block,index+1,output));
                match &item.kind {
                    BlockItemKind::Binding(binding) => {
                        let BindingInitialization::Outputs(outputs)=&binding.initialization else { return None; };
                        let [slot]=binding.receivers() else { return None; };
                        if !outputs.secondary.is_empty() || slot.contextual_storage.is_some()
                            || st.checked_types.expressions.get(&outputs.primary)? != &slot.ty
                        { return None; }
                        let id=ReferenceBindingId { source:owner.clone(),function_span:function.span,
                            declaration_span:slot.span,block_span:region.span,kind:super::super::ReferenceBindingKind::Declared };
                        tasks.extend([Task::Bind(id,slot.ty.clone()),Task::Eval(outputs.primary)]);
                    }
                    BlockItemKind::Evaluation { expression } => {
                        if st.checker_directives.contains_key(expression) {
                            if evaluating_requirement { return None; }
                            let condition=(*dispatch.requirement_conditions.entry((frame.target,*expression))
                                .or_insert_with(|| requirement_condition(body,*expression).map(|(condition,_,_)| condition)))?;
                            evaluating_requirement=true;
                            tasks.extend([Task::DropUnit,Task::Requirement(*expression),Task::Eval(condition)]);
                        } else {
                            let ty=st.checked_types.expressions.get(expression)?;
                            let discard=match ty {
                                ScalarType::Unit=>Task::DropUnit,
                                ScalarType::I32 if st.checker_direct_targets.contains_key(expression)=>Task::DropInteger(ty.clone()),
                                _=>return None,
                            };
                            tasks.extend([discard,Task::Eval(*expression)]);
                        }
                    }
                    BlockItemKind::Assignment { group } => {
                        let assignment=body.assignments.get(&(group.block,group.item))?;
                        let [rhs]=assignment.rhs_evaluations().as_slice() else { return None; };
                        let [destination]=assignment.destinations().as_slice() else { return None; };
                        let AssignmentReplacement::Resolved(ty)=&destination.replacement else { return None; };
                        if assignment.projected_outputs().len()!=0 || st.checked_types.expressions.get(&rhs.expression)?!=ty
                            || st.checked_types.places.get(&destination.destination)?!=ty { return None; }
                        match body.prepared_direct_destination(destination.destination) {
                            Some(DirectDestinationIdentity::Existing(id)) => {
                                let formals=body.boundary.checker_parameter_bindings.as_ref()?;
                                if formals.contains(id) || frame.slots.get(id)?.ty()!=*ty { return None; }
                                tasks.extend([Task::ReplaceLocal(id.clone(),ty.clone()),Task::Eval(rhs.expression)]);
                            }
                            direct => {
                                let p=if let Some(DirectDestinationIdentity::Module(declaration))=direct {
                                    if &declaration.source!=owner || !observed_scalar_storage_type(ty) { return None; }
                                    Place { declaration:declaration.clone(),selectors:Vec::new(),ty:ty.clone(),field:None }
                                } else { Place::indexed(body,destination.destination,ty,owner)? };
                                tasks.extend([Task::WritePlace(p),Task::Eval(rhs.expression)]);
                            }
                        }
                    }
                    _=>return None,
                }
            }
            Task::DropUnit => if !matches!(values.pop()?,ResultValue::Unit) { return None; },
            Task::DropInteger(ty) => if scalar(values.pop()?)?.ty()!=ty { return None; },
            Task::ReplaceLocal(id,ty) => {
                let value=scalar(values.pop()?)?;
                let slot=frame.slots.get_mut(&id)?;
                if value.ty()!=ty || slot.ty()!=ty { return None; }
                *slot=value;
            }
            Task::Bind(id,ty) => {
                let value=scalar(values.pop()?)?;
                if value.ty()!=ty || frame.slots.insert(id,value).is_some() { return None; }
            }
            Task::Eval(at) => {
                let ty=st.checked_types.expressions.get(&at)?;
                if let Some(OccurrenceNode::Block(block)) = st.edges.get(&(
                    OccurrenceParent::Expression(at), OccurrenceEdge::BlockBody,
                )) {
                    if let Some(mut pending) = pending_external_call(project,entry,body,owner,*block,frame,storage) {
                        if evaluating_requirement { return None; }
                        pending.invocation.extend(stack.iter().filter_map(|activation| activation.entered_at.clone()));
                        pending.verified_prefix = VerifiedRequirePrefix::seal(project, verified_prefix)?;
                        dispatch.stop = Some(ProviderStop::External(pending));
                        return None;
                    }
                }
                if st.checker_contextual_occurrences.contains(&at) { return None; }
                if let Some(value)=st.prepared_range_literals.get(&at) {
                    if !integer_literal_fits_type(value,ty) { return None; }
                    values.push(ResultValue::Scalar(ExactValue::Integer(ty.clone(),value.clone())));
                } else if let Some(bits)=st.projected_f32_literals.get(&at) {
                    if *ty!=ScalarType::F32 { return None; }
                    values.push(ResultValue::Scalar(ExactValue::F32(super::super::checker_flow::projected_f32::ExactF32::checked_bits(*bits)?)));
                } else if let Some(bits)=st.observed_f64_literals.get(&at) {
                    if *ty != ScalarType::F64 || !f64::from_bits(*bits).is_finite() { return None; }
                    values.push(ResultValue::Scalar(ExactValue::F64(*bits)));
                } else if let Some(value)=st.observed_bool_literals.get(&at) {
                    values.push(ResultValue::Scalar(ExactValue::Boolean(*value)));
                } else if let Some((id,tag))=st.observed_enum_tags.get(&at) {
                    if !matches!(ty,ScalarType::Enum(expected) if expected==id) { return None; }
                    values.push(ResultValue::Scalar(ExactValue::Enum(id.clone(),*tag)));
                } else if let Some(name)=body.prepared_plain_name(at) {
                    let value=match name {
                        PlainNameIdentity::Lexical(id)=>frame.slots.get(id)?.clone(),
                        PlainNameIdentity::ModuleValue(decl) if &decl.source==owner=>storage.observed_atom(decl)?,
                        _=>return None,
                    };
                    if &value.ty()!=ty { return None; }
                    values.push(ResultValue::Scalar(value));
                } else if let Some((declaration,field))=body.prepared_module_direct_member(at) {
                    if &declaration.source!=owner || !matches!(ty,ScalarType::I32|ScalarType::U8|ScalarType::F32|ScalarType::F64) {
                        return None;
                    }
                    tasks.push(Task::Read(Place { declaration:declaration.clone(),selectors:Vec::new(),
                        ty:ty.clone(),field:Some(field.clone()) }));
                } else if let Some(OccurrenceNode::Place(place))=st.edges.get(&(OccurrenceParent::Expression(at),OccurrenceEdge::ExpressionPlace)) {
                    let place=Place::indexed(body,*place,ty,owner)?;
                    charge_call_work(&mut work,place.selectors.len())?;
                    tasks.push(Task::Read(place.clone()));
                    tasks.extend(place.selectors.iter().map(|(site,_)| Task::Eval(*site)));
                } else if let Some(region)=body.conditionals.get(&at) {
                    let (at,yes,no,output)=match *region {
                        ConditionalRegion::Unit { condition,then_block,.. } if *ty==ScalarType::Unit=>(condition,then_block,None,Output::Unit),
                        ConditionalRegion::Value { condition,then_block,else_block,.. }=>
                            (condition,then_block,Some(else_block),if *ty==ScalarType::Unit { Output::Unit } else { Output::Scalar }),
                        _=>return None,
                    };
                    tasks.extend([Task::Branch(at,yes,no,output),Task::Eval(at)]);
                } else if let Some(cut)=body.short_circuits.get(&at) {
                    if *ty!=ScalarType::Bool || cut.evaluate_right_when==cut.bypass { return None; }
                    tasks.extend([Task::Short(cut.left,cut.evaluate_right_when,cut.right),Task::Eval(cut.left)]);
                } else if let Some((l,op,r))=st.prepared_range_binary.get(&at).or_else(|| st.prepared_machine_integer_binary.get(&at)).or_else(|| st.observed_enum_comparisons.get(&at)) {
                    tasks.extend([Task::Binary(op.clone()),Task::Eval(*r),Task::Eval(*l)]);
                } else if let Some((l,op,r))=st.projected_f32_comparisons.get(&at)
                    .or_else(|| st.projected_f32_math.get(&at)).or_else(|| st.observed_f64_binary.get(&at))
                {
                    tasks.extend([Task::Binary(op.clone()),Task::Eval(*r),Task::Eval(*l)]);
                } else if let Some(operand)=st.observed_bool_negations.get(&at) {
                    tasks.extend([Task::Not,Task::Eval(*operand)]);
                } else if let Some(operand)=st.observed_f32_negations.get(&at) {
                    tasks.extend([Task::NegateF32,Task::Eval(*operand)]);
                } else if let Some(operand)=st.observed_f64_negations.get(&at) {
                    tasks.extend([Task::NegateF64,Task::Eval(*operand)]);
                } else if let Some(operand)=st.observed_integer_negations.get(&at) {
                    tasks.extend([Task::Negate(ty.clone()),Task::Eval(*operand)]);
                } else {
                    let signature=body.checked_call_signatures.get(&at)?;
                    if !matches!(signature.outputs.outputs.as_slice(),[out] if &out.ty==ty) { return None; }
                    let route=if concrete.is_some() && !evaluating_requirement {
                        super::prepare_ranked_callable_forwarder(project,calls,frame.target,body,at)
                    } else { None };
                    let first=usize::from(route.is_some());
                    let n=signature.parameters.len().checked_sub(first)?;
                    tasks.push(Task::Call(at,n,route));
                    charge_call_work(&mut work,n)?;
                    for (i,ty) in signature.parameters.iter().enumerate().rev().filter(|(i,_)|*i>=first) {
                        let arg=edge(at,OccurrenceEdge::CallArgument(i))?;
                        if st.checked_types.expressions.get(&arg)?!=ty { return None; }
                        tasks.push(Task::Eval(arg));
                    }
                }
            }
            Task::Read(place) => {
                let args=values.split_off(values.len().checked_sub(place.selectors.len())?);
                let indices=args.into_iter().map(scalar).collect::<Option<_>>()?;
                let cell=place.cell(indices)?;
                let (value,cost)=if let Some(field)=place.field {
                    use super::super::checker_flow::{FloatFieldCell,ObservedNominalCell};
                    let cell=ObservedNominalCell { cell,structure:field.structure,field:field.index };
                    let overlay = match place.ty {
                        ScalarType::F32 | ScalarType::F64 => {
                            let small = match cell.cell.indices.as_ref() { []=>None,[index]=>Some(*index),_=>None };
                            let indices = if cell.cell.indices.len()>1 { cell.cell.indices.clone().into() } else { small.into() };
                            let key=FloatFieldCell { declaration:cell.cell.declaration.clone(),indices,
                                structure:cell.structure.clone(),field:cell.field };
                            storage.observed_float_field(&key).and_then(|atom| match atom {
                                super::ranked_float::Atom::Single(bits) => Some(ExactValue::F32(
                                    super::super::checker_flow::projected_f32::ExactF32::checked_bits(bits)?)),
                                super::ranked_float::Atom::Double(bits) => Some(ExactValue::F64(bits)),
                            })
                        }
                        ScalarType::I32 | ScalarType::U8 => None,
                        _=>return None,
                    };
                    match overlay {
                        Some(value) => (value,1),
                        None => read_nominal_backing(storage,&cell,&place.ty)?,
                    }
                } else { read_array(storage,&cell,&place.ty)? };
                if value.ty()!=place.ty { return None; }
                charge_call_work(&mut work,cost)?;
                values.push(ResultValue::Scalar(value));
            }
            Task::WritePlace(place) => {
                if evaluating_requirement { return None; }
                let rhs=scalar(values.pop()?)?;
                charge_call_work(&mut work,place.selectors.len())?;
                tasks.push(Task::Write(place.clone(),rhs));
                tasks.extend(place.selectors.iter().map(|(site,_)| Task::Eval(*site)));
            }
            Task::Write(place,value) => {
                if value.ty()!=place.ty { return None; }
                let args=values.split_off(values.len().checked_sub(place.selectors.len())?);
                let indices=args.into_iter().map(scalar).collect::<Option<_>>()?;
                let cell=place.cell(indices)?;
                if let Some(field) = place.field {
                    use super::super::checker_flow::{FloatFieldCell,ObservedNominalCell};
                    let floating = match value {
                        ExactValue::F32(value) => super::ranked_float::Atom::Single(value.0),
                        ExactValue::F64(bits) => super::ranked_float::Atom::Double(bits),
                        ExactValue::Integer(ty,value) => {
                            let cell=ObservedNominalCell { cell,structure:field.structure,field:field.index };
                            let value=i32::try_from(&value).ok()?;
                            if let Some(known)=field_populations.get_mut(&cell.cell.declaration)
                                .and_then(|fields|fields.get_mut(&super::super::ScalarStructFieldId {
                                    structure:cell.structure.clone(),index:cell.field,
                                }))
                            {
                                // A write may invalidate the binary invariant
                                // and a later write may restore it. Preserve
                                // both counts; only an exact binary boundary
                                // may authorize a recursive edge.
                                if let Some(mut counts)=*known {
                                    let old=storage.observed_integer_field(&cell,&ty)
                                        .or_else(||read_nominal_backing(storage,&cell,&ty).and_then(|(atom,cost)| {
                                            charge_call_work(&mut work,cost)?;
                                            rank_value(&atom)
                                        }));
                                    *known=old.and_then(|old|{counts.update(old,value)?; Some(counts)});
                                }
                            }
                            storage.overwrite_integer_field(cell,ty,value)?;
                            continue;
                        }
                        _=>return None,
                    };
                    storage.overwrite_float_field(FloatFieldCell { declaration:cell.declaration,indices:cell.indices.into(),
                        structure:field.structure,field:field.index },floating)?;
                    continue;
                }
                match value {
                    ExactValue::F32(value) if cell.indices.is_empty()=>storage.overwrite_f32_scalar(cell.declaration,value)?,
                    ExactValue::F32(value)=>storage.overwrite_f32_array_element(cell,value)?,
                    ExactValue::F64(bits) if cell.indices.is_empty()=>
                        storage.overwrite_float(cell.declaration,super::ranked_float::Atom::Double(bits))?,
                    ExactValue::F64(bits)=>storage.overwrite_f64_array_element(cell,bits)?,
                    ExactValue::Integer(ty,value) if cell.indices.is_empty()=>
                        storage.overwrite_scalar(&cell.declaration,&ty,&value)?,
                    ExactValue::Integer(ty,value) if storage.has_observed_flat_array(&cell.declaration)=>
                        storage.overwrite_flat_integer(&cell,&ty,&value)?,
                    ExactValue::Integer(ScalarType::I32,value)=>
                        storage.overwrite_i32_array_element(cell,i32::try_from(&value).ok()?)?,
                    ExactValue::Boolean(value) if cell.indices.is_empty()=>
                        storage.overwrite_scalar(&cell.declaration,&ScalarType::Bool,&BigInt::from(u8::from(value)))?,
                    ExactValue::Integer(ScalarType::U8,value) if !cell.indices.is_empty()=>
                        storage.overwrite_u8_array_element(cell,u8::try_from(&value).ok()?)?,
                    ExactValue::Integer(ScalarType::U16,value) if !cell.indices.is_empty()=>
                        storage.overwrite_u16_array_element(cell,u16::try_from(&value).ok()?)?,
                    _=>return None,
                }
            }
            Task::Binary(op) => {
                let r=scalar(values.pop()?)?;
                let l=scalar(values.pop()?)?;
                values.push(ResultValue::Scalar(ordinary_binary(&op,l,r)?));
            }
            Task::Not => {
                let ExactValue::Boolean(value)=scalar(values.pop()?)? else { return None; };
                values.push(ResultValue::Scalar(ExactValue::Boolean(!value)));
            }
            Task::NegateF32 => {
                let ExactValue::F32(value)=scalar(values.pop()?)? else { return None; };
                values.push(ResultValue::Scalar(ExactValue::F32(value.negate())));
            }
            Task::NegateF64 => {
                let ExactValue::F64(bits) = scalar(values.pop()?)? else { return None; };
                let value = -f64::from_bits(bits);
                if !value.is_finite() { return None; }
                values.push(ResultValue::Scalar(ExactValue::F64(value.to_bits())));
            }
            Task::Negate(expected) => {
                let ExactValue::Integer(ty,value)=scalar(values.pop()?)? else { return None; };
                if ty!=expected { return None; }
                let value= -value;
                if !integer_literal_fits_type(&value,&ty) { return None; }
                values.push(ResultValue::Scalar(ExactValue::Integer(ty,value)));
            }
            Task::Requirement(site) => {
                if !evaluating_requirement { return None; }
                evaluating_requirement=false;
                reached_requirement.set(true);
                let ExactValue::Boolean(accepted)=scalar(values.pop()?)? else { return None; };
                #[cfg(test)]
                {
                    let authored=span(site)?;
                    REQUIREMENT_RESULTS.with(|log| log.borrow_mut().push((authored,accepted)));
                }
                if accepted {
                    verified_prefix.push((frame.target.0, body.occurrences.get(site.0)?.span));
                    // Require is not a scope-narrowing operation. Its valid
                    // actual state simply follows the next prepared item.
                    values.push(ResultValue::Unit);
                    continue;
                }
                if let Some(batch)=&mut concrete {
                    batch.refuted.push((frame.target,site));
                    values.push(ResultValue::Unit);
                    continue;
                }
                if collect_completed && !allow_single_failure {
                    let owner = frame.target;
                    // A refutation reports the current open call prefix.
                    // Unlike narrow, require does not prune this activation.
                    let mut paths = traces.as_ref()?.clone();
                    if paths.len()!=stack.len() { return None; }
                    let mut history_segments=segments.clone();
                    for activation in stack.iter().skip(1).rev() {
                        let events=paths.pop()?;
                        let nested=history_segments.len();
                        history_segments.push(events);
                        paths.last_mut()?.push(ObservedStep::Entered {site:activation.entered_at.clone()?,nested});
                    }
                    let history=ObservedTrace::new(paths.pop()?,history_segments,&mut work)?;
                    refutations.push(SelectedRequirement {target:owner,site,history});
                    values.push(ResultValue::Unit);
                    continue;
                }
                if !allow_single_failure {
                    dispatch.stop = Some(ProviderStop::RefutedRow {
                        directive: span(site)?,
                        invocation: stack.iter().filter_map(|activation| activation.entered_at.clone()).collect(),
                        verified_prefix: VerifiedRequirePrefix::seal(project, verified_prefix)?,
                    });
                    return None;
                }
                let owner=frame.target;
                let mut paths=traces.take()?;
                if paths.len()!=stack.len() { return None; }
                // Preserve active entries as open; never forge a return on
                // the failure prefix. Completed nested segments stay shared.
                for activation in stack.iter().skip(1).rev() {
                    let events=paths.pop()?;
                    let nested=segments.len();
                    segments.push(events);
                    paths.last_mut()?.push(ObservedStep::Entered {site:activation.entered_at.clone()?,nested});
                }
                let root=paths.pop()?;
                let history=ObservedTrace::new(root,segments,&mut work)?;
                return Some((None,None,work,Some(SelectedRequirement {target:owner,site,history})));
            }
            Task::Branch(at,yes,no,output) => {
                let ExactValue::Boolean(accepted)=scalar(values.pop()?)? else { return None; };
                if let Some(trace)=traces.as_mut().filter(|_|!evaluating_requirement) {
                    charge_call_work(&mut work,1)?;
                    trace.last_mut()?.push(ObservedStep::Branch {site:span(at)?,accepted});
                }
                if let Some(block)=if accepted { Some(yes) } else { no } { tasks.push(Task::Block(block,0,output)); }
                else if matches!(output,Output::Unit) { values.push(ResultValue::Unit); }
                else { return None; }
            }
            Task::Short(at,conjunction,right) => {
                let ExactValue::Boolean(left)=scalar(values.pop()?)? else { return None; };
                if let Some(trace)=traces.as_mut().filter(|_|!evaluating_requirement) {
                    charge_call_work(&mut work,1)?;
                    trace.last_mut()?.push(ObservedStep::Branch {site:span(at)?,accepted:left});
                }
                if left==conjunction {
                    if traces.is_some() && !evaluating_requirement {
                        tasks.push(Task::RecordEvaluatedRight(right));
                    }
                    tasks.push(Task::Eval(right));
                } else { values.push(ResultValue::Scalar(ExactValue::Boolean(left))); }
            }
            Task::RecordEvaluatedRight(site) => {
                // A short-circuited RHS has no observed result. For an executed
                // RHS retain its source site *after* its child call returns.
                let ResultValue::Scalar(ExactValue::Boolean(accepted))=values.last()? else { return None; };
                charge_call_work(&mut work,1)?;
                traces.as_mut()?.last_mut()?.push(ObservedStep::Branch {site:span(site)?,accepted:*accepted});
            }
            Task::Call(site,n,route) => {
                let args=values.split_off(values.len().checked_sub(n)?).into_iter().map(scalar).collect::<Option<Vec<_>>>()?;
                let signature=body.checked_call_signatures.get(&site)?;
                let [out]=signature.outputs.outputs.as_slice() else { return None; };
                let first=usize::from(route.is_some());
                if !signature.parameters.get(first..)?.iter().cloned().eq(args.iter().map(ExactValue::ty)) { return None; }
                if body.resolved_call_site(site)?.target==ResolvedCallTarget::Core(super::super::CoreOperationId::SintToFloat) {
                    let [ExactValue::Integer(ScalarType::I32,value)]=args.as_slice() else { return None; };
                    if out.ty!=ScalarType::F32 { return None; }
                    let value=super::super::checker_flow::projected_f32::ExactF32::signed_i32(i32::try_from(value).ok()?);
                    values.push(ResultValue::Scalar(ExactValue::F32(value)));
                    continue;
                }
                if body.resolved_call_site(site)?.target==ResolvedCallTarget::Core(super::super::CoreOperationId::FloatTrunc) {
                    let [ExactValue::F64(bits)]=args.as_slice() else { return None; };
                    if out.ty!=ScalarType::F32 { return None; }
                    let value=f64::from_bits(*bits);
                    if !value.is_finite() { return None; }
                    let narrowed=super::super::checker_flow::projected_f32::ExactF32::checked_bits((value as f32).to_bits())?;
                    values.push(ResultValue::Scalar(ExactValue::F32(narrowed)));
                    continue;
                }
                if body.resolved_call_site(site)?.target==ResolvedCallTarget::Core(super::super::CoreOperationId::FloatToSintTrunc) {
                    let [ExactValue::F32(value)]=args.as_slice() else { return None; };
                    if out.ty!=ScalarType::I32 { return None; }
                    values.push(ResultValue::Scalar(ExactValue::Integer(ScalarType::I32,value.truncate_to_i32()?.into())));
                    continue;
                }
                if matches!(body.resolved_call_site(site)?.target,
                    ResolvedCallTarget::Core(super::super::CoreOperationId::IntExtend | super::super::CoreOperationId::IntTrunc))
                {
                    let [ExactValue::Integer(input, value)] = args.as_slice() else { return None; };
                    let (target, converted) = super::super::checker_flow::apply_exact_integer_conversion(
                        body, site, input, value.clone())?;
                    if target != out.ty { return None; }
                    values.push(ResultValue::Scalar(ExactValue::Integer(target, converted)));
                    continue;
                }
                let child=if let Some(route)=route {
                    let batch=concrete.as_mut()?;
                    if route.relays.iter().any(|relay|active.contains(relay)) {return None;}
                    charge_call_work(&mut work,route.relays.len())?;
                    batch.reached.extend(route.relays);
                    route.callback
                } else {
                    authenticate_prepared_direct_edge(project,calls,frame.target.0,body,site,signature)?
                };
                if evaluating_requirement && child.0!=frame.target.0 { return None; }
                if child.0!=frame.target.0 && !completed_namespace_owner(owner,&project.modules.get(child.0)?.source,child.0,Some(visits)) {
                    return None;
                }
                // Read-only calls can be accelerated only when every
                // dependency matches the current exact typed storage value.
                // An unobservable or unsupported row is not a fast result.
                let readonly=if child!=frame.target && !args.is_empty()
                    && signature.parameters.iter().all(|ty| matches!(ty,ScalarType::F32|ScalarType::F64) || is_integer_type(ty))
                    && out.ty!=ScalarType::Unit {
                    dispatch.pure_plans.entry(child).or_insert_with(||
                        ordered_float_prefix::plan_readonly_value_call(project,calls,child)).as_ref()
                } else { None };
                let projected=readonly.and_then(|plan| {
                    let snapshot=plan.reads.iter().map(|(source,ty)| {
                        let value=storage.observed_atom(source)?;
                        (value.ty()==*ty).then_some(value)
                    }).collect::<Option<Vec<_>>>()?;
                    let key=ReadonlyValueKey {arguments:args.clone(),reads:snapshot};
                    charge_call_work(&mut work,n.saturating_add(plan.reads.len()))?;
                    if !evaluating_requirement {
                        if let Some((_,value,inner))=dispatch.latest_pure.get(&child)
                            .filter(|(known,_,inner)|known==&key && (!trace || inner.is_some())) {
                            #[cfg(test)]
                            { dispatch.readonly_hits+=1; }
                            return Some((value.clone(),inner.clone()));
                        }
                    }
                    let locals=plan.function.formals.iter().zip(args.iter().cloned())
                        .map(|((id,_),value)|(id.clone(),value)).collect();
                    let (mut returned,inner)=ordered_float_prefix::evaluate_observed_prefix(
                        &plan.certificate,Some(&plan.function),locals,|source,index,field| {
                            if index.is_some() || field.is_some() {return None;}
                            let index=plan.reads.binary_search_by_key(&(source.range.start,source.range.end),
                                |(decl,_)|(decl.range.start,decl.range.end)).ok()?;
                            (plan.reads[index].0==*source).then(||key.reads[index].clone())
                        },trace && !evaluating_requirement,&mut work,|func,at| {
                            if func.0!=child.0 {return None;}
                            let owner_body=calls.function_body(func.0,func.1,None)?;
                            let source=&project.modules.get(func.0)?.source;
                            Some(SourceSpan::new(source.clone(),owner_body.occurrences.get(at.0)?.span))
                        })?;
                    if returned.len()!=1 {return None;}
                    let value=returned.pop()?;
                    let inner=inner.map(Rc::new);
                    if !evaluating_requirement {
                        dispatch.latest_pure.insert(child,(key,value.clone(),inner.clone()));
                    }
                    Some((value,inner))
                });
                if let Some((value,inner))=projected {
                    if value.ty()!=out.ty { return None; }
                    if let (Some(stacks),Some(inner))=(&mut traces,inner) {
                        let nested=if let Some((_,id))=latest_segment.get(&child).filter(|(known,_)| Rc::ptr_eq(known,&inner)) {
                            *id
                        } else {
                            let base=segments.len();
                            let offset_steps=|steps:&[ObservedStep]| -> Option<Vec<ObservedStep>> {
                                steps.iter().map(|step| Some(match step {
                                    ObservedStep::Call {site,nested}=>ObservedStep::Call {site:site.clone(),nested:base.checked_add(*nested)?},
                                    _=>step.clone(),
                                })).collect()
                            };
                            charge_call_work(&mut work,inner.physical_cost)?;
                            for block in &inner.segments { segments.push(offset_steps(block)?); }
                            let nested=segments.len();
                            segments.push(offset_steps(&inner.root)?);
                            latest_segment.insert(child,(inner,nested));
                            nested
                        };
                        charge_call_work(&mut work,1)?;
                        stacks.last_mut()?.push(ObservedStep::Call {site:span(site)?,nested});
                    }
                    values.push(ResultValue::Scalar(value));
                    continue;
                }
                let mut recursive_field_rank=None;
                let rank=if child==frame.target {
                    let bindings=body.boundary.checker_parameter_bindings.as_deref()?;
                    let advancing=ranges.get(&child).copied().or_else(||
                        // The exact body has already passed direct_symbol. Rank
                        // derives only from the checked recursive edge, not
                        // from how a predicate reads storage.
                        *dispatch.range_ranks.entry(child).or_insert_with(|| structural_advancing_range(body,child)));
                    if let Some(rank)=advancing {
                        if rank.decreases(&frame.slots,bindings,&args,body,storage).is_none() {
                            // The machine operator supplied the exact
                            // successor. A wrapped successor is allowed
                            // only if that separate activation is proven
                            // closed before any possible recursive call.
                            let [ExactValue::Integer(ty,next)]=args.as_slice() else {return None;};
                            let ExactValue::Integer(old_ty,prior)=frame.slots.get(bindings.first()?)?
                                else {return None;};
                            let crossed=if rank.descending {next>prior}else{next<prior};
                            if ty!=old_ty || !crossed {return None;}
                            super::range_envelopes::exact_wrapped_successor_exits(project,calls,child,site,ty,next)?;
                        }
                        None
                    } else if let Some(rank)=dispatch.counter_ranks.entry(child)
                        .or_insert_with(||ModuleCounterRank::plan(body,child,owner)).as_ref()
                    {
                        rank.decreases(frame.counter_entry,storage)?;
                        None
                    } else if let Some(rank)=dispatch.field_population_ranks.entry(child)
                        .or_insert_with(||FieldPopulationRank::plan(body,child,owner)).as_ref()
                    {
                        let current=rank.track(&mut field_populations,storage,&read_nominal_backing,&mut work)?;
                        if current>=frame.field_rank_entry? {return None;}
                        recursive_field_rank=Some(current);
                        None
                    } else {
                    if out.ty==ScalarType::Unit || !matches!(tasks.last(),Some(Task::Finish(..))) { return None; }
                    let use_rank=|slot| -> Option<usize> {
                        let id=bindings.get(slot)?;
                        rank_argument(body,site,slot,id)?;
                        let prior=rank_value(frame.slots.get(id)?)?;
                        let next=rank_value(args.get(slot)?)?;
                        (next>=0 && next.checked_add(1)?==prior).then_some(slot)
                    };
                    Some(match frame.rank { Some(slot)=>use_rank(slot)?, None=>(0..n).find_map(use_rank)? })
                    }
                } else {
                    if !active.insert(child) { return None; }
                    None
                };
                let (_,callee,result)=get_symbol(&mut dispatch.declarations,child)?;
                let output=if result==ScalarType::Unit { Output::Unit } else { Output::Scalar };
                if let Some(traces)=&mut traces { traces.push(Vec::new()); }
                let entered=span(site)?;
                tasks.extend([Task::Finish(Some(entered.clone()),result),Task::Block(callee.structure.root,0,output)]);
                charge_call_work(&mut work,n)?;
                let counter_entry=dispatch.counter_ranks.entry(child).or_insert_with(||
                    ModuleCounterRank::plan(callee,child,&project.modules[child.0].source))
                    .as_ref().and_then(|rank|rank.observed(storage));
                let field_rank_entry=recursive_field_rank.or_else(||dispatch.field_population_ranks.entry(child)
                    .or_insert_with(||FieldPopulationRank::plan(callee,child,&project.modules[child.0].source))
                    .as_ref().and_then(|rank|rank.track(&mut field_populations,storage,&read_nominal_backing,&mut work)));
                if let Some(batch)=&mut concrete { batch.reached.insert(child); }
                if !evaluating_requirement {
                    if let Some(entries)=&mut dispatch.actual_entries { entries.push(child); }
                }
                stack.push(enter(callee,child,args,rank,counter_entry,field_rank_entry,values.len(),Some(entered))?);
            }
            Task::Finish(site,ty) => {
                if values.len()!=frame.value_base.checked_add(1)? { return None; }
                match values.last()? {
                    ResultValue::Unit if ty==ScalarType::Unit=>{},
                    ResultValue::Scalar(value) if value.ty()==ty=>{},
                    _=>return None,
                }
                let closed=stack.pop()?;
                if stack.last().is_none_or(|parent| parent.target!=closed.target) { active.remove(&closed.target); }
                if let (Some(site),Some(traces))=(site,&mut traces) {
                    let trace=traces.pop()?;
                    // Requirement evaluation is hypothetical. Its typed
                    // read-only calls cannot become actual call history.
                    if evaluating_requirement { continue; }
                    charge_call_work(&mut work,trace.len().saturating_add(1))?;
                    let nested=segments.len();
                    segments.push(trace);
                    traces.last_mut()?.push(ObservedStep::Call {site,nested});
                }
            }
        }
    }
    if !stack.is_empty() || !active.is_empty() || values.len()!=1 { return None; }
    let trace=if let Some(mut traces)=traces {
        let root=traces.pop()?;
        if !traces.is_empty() { return None; }
        let mut trace=ObservedTrace::new(root,segments,&mut work)?;
        if !verified_prefix.is_empty() {
            trace.attach_requirements(VerifiedRequirePrefix::seal(project,verified_prefix)?);
        }
        Some(trace)
    } else { None };
    let value=match values.pop()? { ResultValue::Scalar(v)=>Some(v),ResultValue::Unit=>None };
    *caller_storage=next_storage;
    dispatch.completed_refutations = refutations;
    dispatch.completed_concrete_startup = concrete;
    Some((value,trace,work,None))
}
