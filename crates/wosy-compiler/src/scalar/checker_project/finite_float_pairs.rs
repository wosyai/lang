//! Exact ordering cells for readonly pairs of finite IEEE scalar arguments.
//! No sample or floating-point arithmetic is needed to partition a relation.
use super::*;
use super::super::{
    checker_flow::{CallableHistoryCompletion,CallableHistoryStep,IntegerCheckFailure,charge_call_work},
    control::ConditionalRegion,
    reference::{BlockOrdinal,OccurrenceEdge,OccurrenceNode,OccurrenceParent,PlainNameIdentity},
    symbolic_integer::IntegerRelation,
};
use std::cmp::Ordering;

const ORDERS: [Ordering;3]=[Ordering::Less,Ordering::Equal,Ordering::Greater];
const ALL:u8=(1<<ORDERS.len())-1;

enum Item {
    Require { site:OccurrenceOrdinal, accepted:u8 },
    Branch { condition:ByteSpan, accepted:u8, yes:BlockOrdinal, no:Option<BlockOrdinal> },
}

pub(super) struct Plan {
    root:BlockOrdinal,
    blocks:Vec<Vec<Item>>,
}

impl Plan {
    pub(super) fn new(body:&FunctionCallSites)->Option<Self> {
        let [left,right]=body.boundary.parameters.as_slice() else {return None;};
        let [first,second]=body.boundary.checker_parameter_bindings.as_deref()? else {return None;};
        let ty=&left.ty;
        let st=&body.structure;
        if ty!=&right.ty || !matches!(ty,ScalarType::F32|ScalarType::F64)
            || !body.checker_returns_unit() || !body.checker_closed_calling_frame()
            || body.contextual_formal().is_some() || !body.call_occurrences.is_empty()
            || !body.callable_escapes.is_empty() || !st.module_storage_uses.is_empty()
            || st.checker_directives.is_empty() {return None;}
        let atom=|at| {
            if st.checked_types.expressions.get(&at)!=Some(&ScalarType::Bool) {return None;}
            if let Some(&known)=st.observed_bool_literals.get(&at) {return Some(if known {ALL} else {0});}
            let (left,operator,right)=if *ty==ScalarType::F32 {
                st.projected_f32_comparisons.get(&at)?
            } else {
                st.observed_f64_binary.get(&at)?
            };
            let axis=|operand| {
                if st.checked_types.expressions.get(&operand)!=Some(ty) {return None;}
                match body.prepared_plain_name(operand)? {
                    PlainNameIdentity::Lexical(id) if id==first=>Some(0),
                    PlainNameIdentity::Lexical(id) if id==second=>Some(1),
                    _=>None,
                }
            };
            let axes=[axis(*left)?,axis(*right)?];
            let relation=IntegerRelation::from_operator(operator)?;
            Some(ORDERS.into_iter().enumerate().fold(0,|mask,(index,order)| {
                let observed=match axes {
                    [0,1]=>order,
                    [1,0]=>order.reverse(),
                    _=>Ordering::Equal,
                };
                if relation.accepts(observed) { mask | (1<<index) } else { mask }
            }))
        };
        let mut predicates=HashMap::new();
        let mut predicate=|root| {
            // Preserve the prepared short-circuit edges. The already
            // checked frame is read-only, so truth masks are set operations.
            let mut stack=vec![(root,false)];
            while let Some((site,complete))=stack.pop() {
                if predicates.contains_key(&site) {continue;}
                if st.checked_types.expressions.get(&site)!=Some(&ScalarType::Bool) {return None;}
                let value=if let Some(&operand)=st.observed_bool_negations.get(&site) {
                    if !complete {
                        stack.extend([(site,true),(operand,false)]);
                        continue;
                    }
                    ALL ^ *predicates.get(&operand)?
                } else if let Some(cut)=body.short_circuits.get(&site) {
                    if cut.join!=site || cut.evaluate_right_when==cut.bypass {return None;}
                    if !complete {
                        stack.extend([(site,true),(cut.right,false),(cut.left,false)]);
                        continue;
                    }
                    let left=*predicates.get(&cut.left)?;
                    let right=*predicates.get(&cut.right)?;
                    if cut.evaluate_right_when {left & right} else {left | right}
                } else {atom(site)?};
                predicates.insert(site,value);
            }
            predicates.get(&root).copied()
        };
        let mut collected=0usize;
        let blocks=st.blocks.iter().map(|block| {
            if block.unsafe_context {return None;}
            block.items.iter().map(|item| {
                let BlockItemKind::Evaluation {expression}=&item.kind else {return None;};
                let at=*expression;
                if let Some(directive)=st.checker_directives.get(&at) {
                    if directive.operation!=CheckerOperation::Require || directive.output.has_module_values
                        || !directive.output.state_files.is_empty()
                        || !matches!(directive.output.code_value,CheckerCode::Literal(_)) {return None;}
                    let OccurrenceNode::Expression(test)=*st.edges.get(&(
                        OccurrenceParent::Expression(at),OccurrenceEdge::CallArgument(0),
                    ))? else {return None;};
                    if body.occurrences.get(test.0)?.span!=directive.condition {return None;}
                    collected=collected.checked_add(1)?;
                    Some(Item::Require {site:at,accepted:predicate(test)?})
                } else {
                    if st.checked_types.expressions.get(&at)!=Some(&ScalarType::Unit) {return None;}
                    let (test,yes,no)=match body.conditionals.get(&at)? {
                        ConditionalRegion::Value {condition,then_block,else_block,resume,..} if *resume==at=>
                            (*condition,*then_block,Some(*else_block)),
                        ConditionalRegion::Unit {condition,then_block,fallthrough,..} if *fallthrough==at=>
                            (*condition,*then_block,None),
                        _=>return None,
                    };
                    Some(Item::Branch {condition:body.occurrences.get(test.0)?.span,accepted:predicate(test)?,yes,no})
                }
            }).collect::<Option<Vec<_>>>()
        }).collect::<Option<Vec<_>>>()?;
        (collected==st.checker_directives.len()).then_some(Self {root:st.root,blocks})
    }

    pub(super) fn search(&self,
        mut record:impl FnMut(IntegerCheckFailure<'static>,Vec<CallableHistoryStep>)->Option<bool>,
    )->Option<CallableHistoryCompletion> {
        struct Path {
            frames:Vec<(BlockOrdinal,usize)>,
            history:Vec<CallableHistoryStep>,
            mask:u8,
        }
        let mut pending=vec![Path {frames:vec![(self.root,0)],history:Vec::new(),mask:ALL}];
        let mut work=0;
        let mut active=false;
        while let Some(mut path)=pending.pop() {
            while let Some((block,index))=path.frames.last_mut() {
                charge_call_work(&mut work,1)?;
                let Some(item)=self.blocks.get(block.0)?.get(*index) else {
                    path.frames.pop();
                    continue;
                };
                *index=index.checked_add(1)?;
                match *item {
                    Item::Require {site,accepted}=>{
                        active=true;
                        if path.mask & !accepted!=0 {
                            charge_call_work(&mut work,path.history.len().saturating_add(1))?;
                            if record(IntegerCheckFailure {directive:site,state:IntegerInputs::closed(),axes:Vec::new(),
                                equal_axes:Vec::new()},path.history.clone())? {
                                return Some(CallableHistoryCompletion::LimitReached);
                            }
                        }
                        path.mask&=accepted;
                        if path.mask==0 {break;}
                    }
                    Item::Branch {condition,accepted,yes,no}=>{
                        let rejecting=path.mask & !accepted;
                        let passing=path.mask & accepted;
                        if rejecting!=0 {
                            if passing!=0 {
                                charge_call_work(&mut work,path.history.len().checked_add(path.frames.len())?)?;
                                let mut alternate=Path {frames:path.frames.clone(),history:path.history.clone(),mask:rejecting};
                                alternate.history.push(CallableHistoryStep::Branch(condition,false));
                                if let Some(no)=no {alternate.frames.push((no,0));}
                                pending.push(alternate);
                            } else {
                                path.history.push(CallableHistoryStep::Branch(condition,false));
                                if let Some(no)=no {path.frames.push((no,0));}
                                continue;
                            }
                        }
                        if passing==0 {return None;}
                        path.mask=passing;
                        path.history.push(CallableHistoryStep::Branch(condition,true));
                        path.frames.push((yes,0));
                    }
                }
            }
        }
        Some(CallableHistoryCompletion::Exhausted(active))
    }
}
