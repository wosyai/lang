//! Exact ordering cells for read-only finite IEEE scalar relations.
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
enum Operand { Axis(usize,bool), Fixed(u64) }

#[derive(Clone, Copy)]
enum Predicate {
    Pair(u8),
    ReflectedPair(u8),
    Threshold { axis: usize, key: u64, relation: IntegerRelation },
    Not(OccurrenceOrdinal),
    ShortCircuit { left: OccurrenceOrdinal, right: OccurrenceOrdinal, and: bool },
}

#[derive(Clone, Copy)]
struct Range { low: u64, high: u64 }

#[derive(Clone, Copy)]
struct Cell { axes: [Range; 2], mask: u8, reflected: u8, zero: u64 }

impl Range {
    fn magnitude(self, sign: Ordering, zero: u64) -> Option<Self> {
        match sign {
            Ordering::Less if self.low < zero =>
                Some(Self {low:zero-self.high.min(zero-1),high:zero-self.low}),
            Ordering::Equal if self.low<=zero && zero<=self.high =>
                Some(Self {low:0,high:0}),
            Ordering::Greater if self.high>zero =>
                Some(Self {low:self.low.max(zero+1)-zero,high:self.high-zero}),
            _=>None,
        }
    }
}

fn possible_order(a:Range,b:Range)->u8 {
    u8::from(a.low<b.high)
        | (u8::from(a.low<=b.high && b.low<=a.high)<<1)
        | (u8::from(a.high>b.low)<<2)
}

fn signed_order(a:Ordering,b:Ordering,magnitude:Ordering)->Ordering {
    if a!=b { a.cmp(&b) }
    else { match a {
        Ordering::Less=>magnitude.reverse(),
        Ordering::Equal=>Ordering::Equal,
        Ordering::Greater=>magnitude,
    }}
}

fn order_mask(order:Ordering)->u8 {
    match order {Ordering::Less=>1,Ordering::Equal=>2,Ordering::Greater=>4}
}

impl Cell {
    fn retain(mut self, mask: u8) -> Option<Self> {
        let [a,b]=self.axes;
        self.mask&=mask & possible_order(a,b);
        (self.mask!=0 && self.reflected!=0 && (self.reflected==ALL || self.reflected_feasible(a,b))).then_some(self)
    }

    fn reflected_feasible(self,a:Range,b:Range)->bool {
        for a_sign in ORDERS {
            let Some(ma)=a.magnitude(a_sign,self.zero) else {continue;};
            for b_sign in ORDERS {
                let Some(mb)=b.magnitude(b_sign,self.zero) else {continue;};
                let magnitudes=possible_order(ma,mb);
                for magnitude in ORDERS {
                    if magnitudes&order_mask(magnitude)==0 {continue;}
                    let normal=signed_order(a_sign,b_sign,magnitude);
                    let reflected=signed_order(a_sign,b_sign.reverse(),magnitude);
                    if self.mask&order_mask(normal)!=0 && self.reflected&order_mask(reflected)!=0 {
                        return true;
                    }
                }
            }
        }
        false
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
    zero:u64,
    paired:bool,
}

fn pure_unary_return(helper:&FunctionCallSites,ty:&ScalarType)->Option<bool> {
    let [formal]=helper.boundary.parameters.as_slice() else {return None;};
    let [binding]=helper.boundary.checker_parameter_bindings.as_deref()? else {return None;};
    let [result]=helper.boundary.results.as_slice() else {return None;};
    if &formal.ty!=ty || &result.ty!=ty || !helper.checker_closed_calling_frame()
        || helper.contextual_formal().is_some() || !helper.call_occurrences.is_empty()
        || !helper.callable_escapes.is_empty() || !helper.structure.module_storage_uses.is_empty()
        || !helper.structure.checker_directives.is_empty() {return None;}
    let [root]=helper.structure.blocks.as_slice() else {return None;};
    let [item]=root.items.as_slice() else {return None;};
    let BlockItemKind::FinalOutput(output)=item.kind else {return None;};
    if output.output!=0 || root.unsafe_context || root.final_outputs().count()!=1 {return None;}
    let mut at=output.expression;
    let mut negate=false;
    loop {
        if helper.structure.checked_types.expressions.get(&at)!=Some(ty) {return None;}
        if let Some(&operand)=if *ty==ScalarType::F32 {
            helper.structure.observed_f32_negations.get(&at)
        } else {helper.structure.observed_f64_negations.get(&at)} {
            negate=!negate;
            at=operand;
            continue;
        }
        return matches!(helper.prepared_plain_name(at),Some(PlainNameIdentity::Lexical(id)) if id==binding)
            .then_some(negate);
    }
}

fn original_unary_calls(
    project:&ScalarProject,calls:&ProjectCallSiteResults,body:&FunctionCallSites,ty:&ScalarType,
)->Option<HashMap<OccurrenceOrdinal,(OccurrenceOrdinal,bool)>> {
    let st=&body.structure;
    let mut known=HashMap::new();
    let mut site_map=HashMap::new();
    for call in &body.call_occurrences {
        let at=call.ordinal;
        let ResolvedCallTarget::ModuleCallable {source,declaration_span,concrete:ConcreteCallSelection::Declaration}=
            &body.resolved_call_site(at)?.target else {return None;};
        let &(module,item)=st.checker_direct_targets.get(&at)?;
        let owner=project.modules.get(module)?;
        let ScalarItem::Function(function)=owner.items.get(item)? else {return None;};
        if source!=&owner.source || *declaration_span!=function.name_span
            || !function.generic_parameters.is_empty() || !function.overload_arms.is_empty() {return None;}
        let signature=body.checked_call_signatures.get(&at)?;
        let [input]=signature.parameters.as_slice() else {return None;};
        let [result]=signature.outputs.outputs.as_slice() else {return None;};
        if input!=ty || &result.ty!=ty || signature.overload.is_some() || signature.overload_origin.is_some() {
            return None;
        }
        let OccurrenceNode::Expression(argument)=*st.edges.get(&(
            OccurrenceParent::Expression(at),OccurrenceEdge::CallArgument(0),
        ))? else {return None;};
        if [at,argument].iter().any(|site|st.checked_types.expressions.get(site)!=Some(ty)) {return None;}
        let negate=match known.get(&(module,item)) {
            Some(&negate)=>negate,
            None=>{
                let negate=pure_unary_return(calls.function_body(module,item,None)?,ty)?;
                known.insert((module,item),negate);
                negate
            }
        };
        if site_map.insert(at,(argument,negate)).is_some() {return None;}
    }
    Some(site_map)
}

impl Plan {
    pub(super) fn new(project:&ScalarProject,calls:&ProjectCallSiteResults,body:&FunctionCallSites)->Option<Self> {
        let (left,rest)=body.boundary.parameters.split_first()?;
        let (first,ids)=body.boundary.checker_parameter_bindings.as_deref()?.split_first()?;
        let second=match (rest,ids) {
            ([],[])=>None,
            ([right],[id]) if right.ty==left.ty=>Some(id),
            _=>return None,
        };
        let ty=&left.ty;
        let [result]=body.boundary.results.as_slice() else {return None;};
        let result=&result.ty;
        let st=&body.structure;
        if !matches!(ty,ScalarType::F32|ScalarType::F64)
            || !(*result==ScalarType::Unit || *result==ScalarType::Bool || result==ty)
            || !body.checker_closed_calling_frame()
            || body.contextual_formal().is_some()
            || !body.callable_escapes.is_empty() || !st.module_storage_uses.is_empty()
            || st.checker_directives.is_empty() {return None;}
        let (sign,largest)=if *ty==ScalarType::F32 {
            (1u64<<31,0x7f7f_ffff)
        } else {(1u64<<63,0x7fef_ffff_ffff_ffff)};
        let extent=Range {low:sign-largest,high:sign+largest};
        let unary_calls=original_unary_calls(project,calls,body,ty)?;
        let identities=if *ty==ScalarType::F32 {&st.projected_f32_locals} else {&st.observed_f64_locals};
        let mut locals=HashMap::new();
        for (ordinal,block) in st.blocks.iter().enumerate() {
            for item in &block.items {
                let BlockItemKind::Binding(binding)=&item.kind else {continue;};
                let [receiver]=binding.receivers() else {return None;};
                let BindingInitialization::Outputs(outputs)=&binding.initialization else {return None;};
                if &receiver.ty!=ty || receiver.contextual_storage.is_some() || !outputs.secondary.is_empty() {
                    return None;
                }
                let id=identities.get(&(BlockOrdinal(ordinal),item.position))?;
                if id.kind!=super::super::ReferenceBindingKind::Declared || id.declaration_span!=receiver.span
                    || id.block_span!=block.span || locals.insert(id,outputs.primary).is_some() {return None;}
            }
        }
        let flip=|value:Operand| match value {
            Operand::Axis(axis,negative)=>Operand::Axis(axis,!negative),
            Operand::Fixed(key)=>Operand::Fixed(if key<sign {sign+(sign-key)} else {sign-(key-sign)}),
        };
        let mut sources=HashMap::new();
        let mut operand=|mut at| {
            let mut trail:Vec<(OccurrenceOrdinal,bool)>=Vec::new();
            let mut visited=HashSet::new();
            let mut value=loop {
                if let Some(&ready)=sources.get(&at) {break ready;}
                if !visited.insert(at) || st.checked_types.expressions.get(&at)!=Some(ty) {return None;}
                if let Some(&next)=if *ty==ScalarType::F32 {
                    st.observed_f32_negations.get(&at)
                } else {st.observed_f64_negations.get(&at)} {
                    trail.push((at,true));
                    at=next;
                    continue;
                }
                if let Some(&(argument,negation))=unary_calls.get(&at) {
                    trail.push((at,negation));
                    at=argument;
                    continue;
                }
                if let Some(PlainNameIdentity::Lexical(id))=body.prepared_plain_name(at) {
                    if id==first { break Operand::Axis(0,false); }
                    if Some(id)==second { break Operand::Axis(1,false); }
                    let &initializer=locals.get(id)?;
                    trail.push((at,false));
                    at=initializer;
                    continue;
                }
                let bits=if *ty==ScalarType::F32 {
                    u64::from(*st.projected_f32_literals.get(&at)?)
                } else {*st.observed_f64_literals.get(&at)?};
                let magnitude=bits & !sign;
                if magnitude>largest {return None;}
                break Operand::Fixed(if bits&sign!=0 {sign-magnitude} else {sign+magnitude});
            };
            sources.insert(at,value);
            for (source,negation) in trail.into_iter().rev() {
                if negation {value=flip(value);}
                sources.insert(source,value);
            }
            Some(value)
        };
        // Every skipped binding is a total value-only operation, including
        // a declaration outside the active branch or not used by a require.
        for &initializer in locals.values() { operand(initializer)?; }
        if result==ty {
            // A direct float output is observationally irrelevant to an
            // independently checked activation, but must still be total.
            for block in &st.blocks {
                for slot in block.final_outputs() {
                    if slot.output!=0 || st.checked_types.expressions.get(&slot.expression)!=Some(ty) {return None;}
                    if !matches!(body.conditionals.get(&slot.expression),Some(ConditionalRegion::Value {..})) {
                        operand(slot.expression)?;
                    }
                }
            }
        }
        let mut atom=|at| {
            use Operand::{Axis,Fixed};
            if let Some(&known)=st.observed_bool_literals.get(&at) {
                return Some(Predicate::Pair(if known {ALL} else {0}));
            }
            let (left,operator,right)=if *ty==ScalarType::F32 {
                st.projected_f32_comparisons.get(&at)?
            } else {st.observed_f64_binary.get(&at)?};
            let relation=IntegerRelation::from_operator(operator)?;
            let constant=|order| Predicate::Pair(if relation.accepts(order) {ALL} else {0});
            let reflected_key=|key:u64| if key<sign {sign+(sign-key)} else {sign-(key-sign)};
            let axis_fixed=|axis,negated,key,relation:IntegerRelation| if negated {
                Predicate::Threshold {axis,key:reflected_key(key),relation:relation.reversed()}
            } else {Predicate::Threshold {axis,key,relation}};
            Some(match (operand(*left)?,operand(*right)?) {
                (Axis(a,an),Axis(b,bn)) if a==b && an==bn => constant(Ordering::Equal),
                (Axis(a,an),Axis(b,_)) if a==b => axis_fixed(a,an,sign,relation),
                (Axis(a,an),Axis(_,bn)) => {
                    let (an,bn,relation)=if a==0 {(an,bn,relation)} else {(bn,an,relation.reversed())};
                    let relation=if an {relation.reversed()} else {relation};
                    let mask=ORDERS.into_iter().enumerate().fold(0,|mask,(index,order)|
                        if relation.accepts(order) {mask | (1<<index)} else {mask});
                    if an==bn {Predicate::Pair(mask)} else {Predicate::ReflectedPair(mask)}
                }
                (Fixed(a),Fixed(b)) => constant(a.cmp(&b)),
                (Axis(axis,negated),Fixed(key)) => axis_fixed(axis,negated,key,relation),
                (Fixed(key),Axis(axis,negated)) => axis_fixed(axis,negated,key,relation.reversed()),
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
            let mut planned=Vec::new();
            for item in &block.items {
                let (at,expected)=match &item.kind {
                    BlockItemKind::Binding(_)=>continue,
                    BlockItemKind::Evaluation {expression}=>(*expression,&ScalarType::Unit),
                    BlockItemKind::FinalOutput(slot) if slot.output==0 && *result!=ScalarType::Unit => {
                        if st.checked_types.expressions.get(&slot.expression)!=Some(result) {return None;}
                        if body.conditionals.get(&slot.expression).is_none() {
                            if *result==ScalarType::Bool {prepare_predicate(slot.expression)?;}
                            continue;
                        }
                        (slot.expression,result)
                    }
                    _=>return None,
                };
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
                    planned.push(Item::Require {site:at,obligation});
                } else {
                    if st.checked_types.expressions.get(&at)!=Some(expected) {return None;}
                    let (test,yes,no)=match body.conditionals.get(&at)? {
                        ConditionalRegion::Value {condition,then_block,else_block,resume,..} if *resume==at=>
                            (*condition,*then_block,Some(*else_block)),
                        ConditionalRegion::Unit {condition,then_block,fallthrough,..} if *fallthrough==at=>
                            (*condition,*then_block,None),
                        _=>return None,
                    };
                    planned.push(Item::Branch {condition:body.occurrences.get(test.0)?.span,predicate:prepare_predicate(test)?,yes,no});
                }
            }
            Some(planned)
        }).collect::<Option<Vec<_>>>()?;
        (collected==st.checker_directives.len()).then_some(Self {root:st.root,blocks,predicates,extent,zero:sign,paired:second.is_some()})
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
                        Predicate::ReflectedPair(accepted)=>{
                            for cell in input {
                                yes.extend(Cell {reflected:cell.reflected&accepted,..cell}.retain(ALL));
                                no.extend(Cell {reflected:cell.reflected&(ALL^accepted),..cell}.retain(ALL));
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
        let other=if self.paired {self.extent} else {Range {low:self.zero,high:self.zero}};
        let cell=Cell {axes:[self.extent,other],mask:ALL,reflected:ALL,zero:self.zero};
        let mut pending=vec![Path {frames:vec![(self.root,0)],history:Vec::new(),cells:vec![cell]}];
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
    fn reflection_masks_match_exhaustive_small_ordered_domains() {
        for lo_a in 0..=6 {
            for hi_a in lo_a..=6 {
                for lo_b in 0..=6 {
                    for hi_b in lo_b..=6 {
                        let axes=[Range {low:lo_a,high:hi_a},Range {low:lo_b,high:hi_b}];
                        for mask in 1..=ALL {
                            for reflected in 1..=ALL {
                                let cell=Cell {axes,mask,reflected,zero:3};
                                let exists=(lo_a..=hi_a).any(|a| (lo_b..=hi_b).any(|b|
                                    mask&order_mask(a.cmp(&b))!=0 && reflected&order_mask(a.cmp(&(6-b)))!=0));
                                assert_eq!(cell.retain(ALL).is_some(),exists);
                                if let Some(cell)=cell.retain(ALL) {
                                    for relation in [IntegerRelation::from_operator(&BinaryOperator::Less).unwrap(),
                                        IntegerRelation::from_operator(&BinaryOperator::Equal).unwrap()]
                                    {
                                        for axis in [0,1] {
                                            let mut yes=Vec::new();
                                            let mut no=Vec::new();
                                            cell.threshold(axis,3,relation,&mut yes,&mut no);
                                            let expected=(lo_a..=hi_a).any(|a| (lo_b..=hi_b).any(|b|
                                                mask&order_mask(a.cmp(&b))!=0 && reflected&order_mask(a.cmp(&(6-b)))!=0
                                                && relation.accepts([a,b][axis].cmp(&3))));
                                            assert_eq!(!yes.is_empty(),expected);
                                            assert!(yes.iter().chain(&no).all(|part| part.retain(ALL).is_some()));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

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
                    let cell=Cell {axes:[a,b],mask,reflected:ALL,zero:3};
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
