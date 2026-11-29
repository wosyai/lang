//! Exact ordering cells for readonly pairs of finite IEEE scalar arguments.
//! Numeric keys preserve every representable finite value; signed zeros share a key.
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
    Require { site:OccurrenceOrdinal, obligation:Obligation },
    Branch { condition:ByteSpan, predicate:OccurrenceOrdinal, yes:BlockOrdinal, no:Option<BlockOrdinal> },
}

enum Obligation {
    Literal(bool),
    Predicate(OccurrenceOrdinal),
}

#[derive(Clone, Copy)]
enum Operand { Axis(usize), Fixed(u64) }

#[derive(Clone, Copy)]
enum Predicate {
    Pair(u8),
    Threshold { axis: usize, key: u64, relation: IntegerRelation },
    Not(OccurrenceOrdinal),
    ShortCircuit { left: OccurrenceOrdinal, right: OccurrenceOrdinal, and: bool },
}

#[derive(Clone, Copy)]
struct Range { low: u64, high: u64 }

#[derive(Clone, Copy)]
struct Cell { axes: [Range; 2], mask: u8 }

impl Cell {
    fn retain(mut self, mask: u8) -> Option<Self> {
        let [a,b]=self.axes;
        let feasible=u8::from(a.low<b.high)
            | (u8::from(a.low<=b.high && b.low<=a.high)<<1)
            | (u8::from(a.high>b.low)<<2);
        self.mask&=mask & feasible;
        (self.mask!=0).then_some(self)
    }

    fn threshold(self, axis: usize, key: u64, relation: IntegerRelation, yes:&mut Vec<Self>, no:&mut Vec<Self>) {
        let Range {low,high}=self.axes[axis];
        if high<key || low>key {
            if relation.accepts(low.cmp(&key)) {yes.push(self);} else {no.push(self);}
            return;
        }
        let mut runs=[None::<(bool,Range)>;3];
        let mut count=0usize;
        let mut push=|accept,low,high| {
            if let Some((_,range))=count.checked_sub(1).and_then(|index|runs[index].as_mut())
                .filter(|(previous,_)| *previous==accept) {
                range.high=high;
            } else {
                runs[count]=Some((accept,Range {low,high}));
                count+=1;
            }
        };
        if low<key {push(relation.accepts(Ordering::Less),low,key-1);}
        push(relation.accepts(Ordering::Equal),key,key);
        if key<high {push(relation.accepts(Ordering::Greater),key+1,high);}
        for (accept,range) in runs.into_iter().flatten() {
            let mut cell=self;
            cell.axes[axis]=range;
            if let Some(cell)=cell.retain(ALL) {
                if accept {yes.push(cell);} else {no.push(cell);}
            }
        }
    }
}

pub(super) struct Plan {
    root:BlockOrdinal,
    blocks:Vec<Vec<Item>>,
    predicates:HashMap<OccurrenceOrdinal,Predicate>,
    extent:Range,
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
        let (sign,largest)=if *ty==ScalarType::F32 {
            (1u64<<31,0x7f7f_ffff)
        } else {(1u64<<63,0x7fef_ffff_ffff_ffff)};
        let extent=Range {low:sign-largest,high:sign+largest};
        let operand=|mut at| {
            let mut negated=false;
            loop {
                if st.checked_types.expressions.get(&at)!=Some(ty) {return None;}
                if let Some(&next)=if *ty==ScalarType::F32 {
                    st.observed_f32_negations.get(&at)
                } else {st.observed_f64_negations.get(&at)} {
                    negated=!negated;
                    at=next;
                    continue;
                }
                break;
            }
            if !negated && at.0<body.occurrences.len() {
                match body.prepared_plain_name(at) {
                    Some(PlainNameIdentity::Lexical(id)) if id==first=>return Some(Operand::Axis(0)),
                    Some(PlainNameIdentity::Lexical(id)) if id==second=>return Some(Operand::Axis(1)),
                    _=>{}
                }
            }
            let bits=if *ty==ScalarType::F32 {
                u64::from(*st.projected_f32_literals.get(&at)?)
            } else {*st.observed_f64_literals.get(&at)?};
            let magnitude=bits & !sign;
            if magnitude>largest {return None;}
            let negative=bits&sign!=0;
            Some(Operand::Fixed(if negative^negated {sign-magnitude} else {sign+magnitude}))
        };
        let atom=|at| {
            use Operand::{Axis,Fixed};
            if let Some(&known)=st.observed_bool_literals.get(&at) {
                return Some(Predicate::Pair(if known {ALL} else {0}));
            }
            let (left,operator,right)=if *ty==ScalarType::F32 {
                st.projected_f32_comparisons.get(&at)?
            } else {st.observed_f64_binary.get(&at)?};
            let relation=IntegerRelation::from_operator(operator)?;
            let constant=|order| Predicate::Pair(if relation.accepts(order) {ALL} else {0});
            Some(match (operand(*left)?,operand(*right)?) {
                (Axis(a),Axis(b)) if a==b => constant(Ordering::Equal),
                (Axis(a),Axis(_)) => {
                    let relation=if a==0 {relation} else {relation.reversed()};
                    Predicate::Pair(ORDERS.into_iter().enumerate().fold(0,|mask,(index,order)|
                        if relation.accepts(order) {mask | (1<<index)} else {mask}))
                }
                (Fixed(a),Fixed(b)) => constant(a.cmp(&b)),
                (Axis(axis),Fixed(key)) => Predicate::Threshold {axis,key,relation},
                (Fixed(key),Axis(axis)) => Predicate::Threshold {axis,key,relation:relation.reversed()},
            })
        };
        let mut predicates=HashMap::new();
        let mut prepare_predicate=|root| {
            let mut stack=vec![root];
            while let Some(site)=stack.pop() {
                if predicates.contains_key(&site) {continue;}
                if st.checked_types.expressions.get(&site)!=Some(&ScalarType::Bool) {return None;}
                let value=if let Some(&operand)=st.observed_bool_negations.get(&site) {
                    stack.push(operand);
                    Predicate::Not(operand)
                } else if let Some(cut)=body.short_circuits.get(&site) {
                    if cut.join!=site || cut.evaluate_right_when==cut.bypass {return None;}
                    stack.extend([cut.right,cut.left]);
                    Predicate::ShortCircuit {left:cut.left,right:cut.right,and:cut.evaluate_right_when}
                } else {atom(site)?};
                predicates.insert(site,value);
            }
            Some(root)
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
                    let obligation=if let Some(CheckerPredicate::Boolean(value))=&directive.predicate {
                        // A typed authored boolean can already be a prepared
                        // literal without a redundant argument occurrence.
                        Obligation::Literal(*value)
                    } else {
                        let OccurrenceNode::Expression(test)=*st.edges.get(&(
                            OccurrenceParent::Expression(at),OccurrenceEdge::CallArgument(0),
                        ))? else {return None;};
                        if body.occurrences.get(test.0)?.span!=directive.condition {return None;}
                        Obligation::Predicate(prepare_predicate(test)?)
                    };
                    collected=collected.checked_add(1)?;
                    Some(Item::Require {site:at,obligation})
                } else {
                    if st.checked_types.expressions.get(&at)!=Some(&ScalarType::Unit) {return None;}
                    let (test,yes,no)=match body.conditionals.get(&at)? {
                        ConditionalRegion::Value {condition,then_block,else_block,resume,..} if *resume==at=>
                            (*condition,*then_block,Some(*else_block)),
                        ConditionalRegion::Unit {condition,then_block,fallthrough,..} if *fallthrough==at=>
                            (*condition,*then_block,None),
                        _=>return None,
                    };
                    Some(Item::Branch {condition:body.occurrences.get(test.0)?.span,predicate:prepare_predicate(test)?,yes,no})
                }
            }).collect::<Option<Vec<_>>>()
        }).collect::<Option<Vec<_>>>()?;
        (collected==st.checker_directives.len()).then_some(Self {root:st.root,blocks,predicates,extent})
    }

    fn split(&self, root:OccurrenceOrdinal, cells:Vec<Cell>)->Option<(Vec<Cell>,Vec<Cell>)> {
        enum Eval {
            Visit(OccurrenceOrdinal),
            Negate,
            Right { operand:OccurrenceOrdinal, and:bool },
            Merge { skipped:Vec<Cell>, and:bool },
        }
        let mut stack=vec![Eval::Visit(root)];
        let (mut yes,mut no)=(cells,Vec::new());
        while let Some(step)=stack.pop() {
            match step {
                Eval::Visit(at)=>{
                    if yes.is_empty() {continue;}
                    let input=std::mem::take(&mut yes);
                    match *self.predicates.get(&at)? {
                        Predicate::Pair(accepted)=>{
                            yes.reserve(input.len());
                            for cell in input {
                                yes.extend(cell.retain(accepted));
                                no.extend(cell.retain(ALL^accepted));
                            }
                        }
                        Predicate::Threshold {axis,key,relation}=>{
                            for cell in input {cell.threshold(axis,key,relation,&mut yes,&mut no);}
                        }
                        Predicate::Not(operand)=>{
                            yes=input;
                            stack.extend([Eval::Negate,Eval::Visit(operand)]);
                        }
                        Predicate::ShortCircuit {left,right,and}=>{
                            yes=input;
                            stack.extend([Eval::Right {operand:right,and},Eval::Visit(left)]);
                        }
                    }
                }
                Eval::Negate=>std::mem::swap(&mut yes,&mut no),
                Eval::Right {operand,and}=>{
                    if !and {std::mem::swap(&mut yes,&mut no);}
                    let skipped=std::mem::take(&mut no);
                    stack.extend([Eval::Merge {skipped,and},Eval::Visit(operand)]);
                }
                Eval::Merge {skipped,and}=>{
                    if and {no.extend(skipped);} else {yes.extend(skipped);}
                }
            }
        }
        Some((yes,no))
    }

    pub(super) fn search(&self,
        mut record:impl FnMut(IntegerCheckFailure<'static>,Vec<CallableHistoryStep>)->Option<bool>,
    )->Option<CallableHistoryCompletion> {
        struct Path {
            frames:Vec<(BlockOrdinal,usize)>,
            history:Vec<CallableHistoryStep>,
            cells:Vec<Cell>,
        }
        let mut pending=vec![Path {frames:vec![(self.root,0)],history:Vec::new(),cells:vec![Cell {axes:[self.extent;2],mask:ALL}]}];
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
                    Item::Require {site,ref obligation}=>{
                        active=true;
                        let cells=std::mem::take(&mut path.cells);
                        let (passing,rejecting)=match *obligation {
                            Obligation::Literal(true)=>(cells,Vec::new()),
                            Obligation::Literal(false)=>(Vec::new(),cells),
                            Obligation::Predicate(predicate)=>self.split(predicate,cells)?,
                        };
                        if !rejecting.is_empty() {
                            charge_call_work(&mut work,path.history.len().saturating_add(1))?;
                            if record(IntegerCheckFailure {directive:site,state:IntegerInputs::closed(),axes:Vec::new(),
                                equal_axes:Vec::new()},path.history.clone())? {
                                return Some(CallableHistoryCompletion::LimitReached);
                            }
                        }
                        if passing.is_empty() {break;}
                        path.cells=passing;
                    }
                    Item::Branch {condition,predicate,yes,no}=>{
                        let (passing,rejecting)=self.split(predicate,std::mem::take(&mut path.cells))?;
                        if !rejecting.is_empty() {
                            if !passing.is_empty() {
                                charge_call_work(&mut work,path.history.len().checked_add(path.frames.len())?)?;
                                let mut alternate=Path {frames:path.frames.clone(),history:path.history.clone(),cells:rejecting};
                                alternate.history.push(CallableHistoryStep::Branch(condition,false));
                                if let Some(no)=no {alternate.frames.push((no,0));}
                                pending.push(alternate);
                            } else {
                                path.cells=rejecting;
                                path.history.push(CallableHistoryStep::Branch(condition,false));
                                if let Some(no)=no {path.frames.push((no,0));}
                                continue;
                            }
                        }
                        if passing.is_empty() {return None;}
                        path.cells=passing;
                        path.history.push(CallableHistoryStep::Branch(condition,true));
                        path.frames.push((yes,0));
                    }
                }
            }
        }
        Some(CallableHistoryCompletion::Exhausted(active))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finite_threshold_cells_match_exhaustive_small_ordered_domains() {
        fn enumerated(cell:Cell)->u64 {
            let [left,right]=cell.axes;
            let mut bits=0u64;
            for a in left.low..=left.high {
                for b in right.low..=right.high {
                    let order=ORDERS.iter().position(|&order|order==a.cmp(&b)).unwrap();
                    if cell.mask&(1<<order)!=0 {bits|=1<<(a*6+b);}
                }
            }
            bits
        }
        fn disjoint_union(cells:&[Cell])->u64 {
            let mut seen=0;
            for cell in cells {
                let current=enumerated(*cell);
                assert_ne!(current,0);
                assert_eq!(seen&current,0);
                seen|=current;
            }
            seen
        }
        let mut ranges=Vec::new();
        for low in 0..6 {
            for high in low..6 {ranges.push(Range {low,high});}
        }
        for &a in &ranges {
            for &b in &ranges {
                for mask in 1..=ALL {
                    let cell=Cell {axes:[a,b],mask};
                    let all=enumerated(cell);
                    let Some(cell)=cell.retain(ALL) else {assert_eq!(all,0); continue;};
                    for axis in [0,1] {
                        for key in 0..6 {
                            for op in [BinaryOperator::Equal,BinaryOperator::NotEqual,BinaryOperator::Less,
                                BinaryOperator::LessEqual,BinaryOperator::Greater,BinaryOperator::GreaterEqual]
                            {
                                let relation=IntegerRelation::from_operator(&op).unwrap();
                                let (mut yes,mut no)=(Vec::new(),Vec::new());
                                cell.threshold(axis,key,relation,&mut yes,&mut no);
                                let expected=all & (0..36).filter(|i| {
                                    let value=if axis==0 {i/6} else {i%6};
                                    relation.accepts(value.cmp(&key))
                                }).fold(0,|mask,index|mask|(1<<index));
                                assert_eq!(disjoint_union(&yes),expected);
                                assert_eq!(disjoint_union(&no),all^expected);
                            }
                        }
                    }
                }
            }
        }
    }
}
