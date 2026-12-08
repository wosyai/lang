//! Exact ordering cells for read-only finite IEEE scalar relations.
//! Numeric keys preserve every representable finite value; signed zeros share a key.
use super::*;
use super::super::{
    checker_flow::{CallableHistoryCompletion,CallableHistoryStep,IntegerCheckFailure,charge_call_work,
        difference_bounds::{Arc,DifferenceBounds,signed_comparison_alternatives}},
    control::ConditionalRegion,
    reference::{BlockOrdinal,OccurrenceEdge,OccurrenceNode,OccurrenceParent,PlainNameIdentity},
    symbolic_integer::IntegerRelation,
};
use std::rc::Rc;

enum Item {
    Directive { site:OccurrenceOrdinal, obligation:Obligation, narrowing:bool },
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
    Literal(bool),
    Compare(Operand,Operand,IntegerRelation),
    Not(OccurrenceOrdinal),
    ShortCircuit { left:OccurrenceOrdinal,right:OccurrenceOrdinal,and:bool },
}

// Finite IEEE ranks form a contiguous ordered integer domain. The two
// signed zero representations share their numeric rank; negation reverses
// the ranks exactly, including subnormals. No float arithmetic is performed
// by this representation. Every path retains one joint constraint system,
// not unrelated per-operand minima and maxima.
#[derive(Clone)]
struct RankCell {
    axes: Rc<Vec<(BigInt,BigInt)>>,
    relations: Rc<Vec<Arc>>,
}

impl RankCell {
    fn cut(&self,left:Operand,right:Operand,relation:IntegerRelation,arity:usize,zero:u64,
           work:&mut usize)->Option<Vec<Self>> {
        let coordinate=|operand|match operand {
            Operand::Axis(axis,negated)=>(axis,negated,BigInt::default()),
            Operand::Fixed(key)=>(arity,false,BigInt::from(key)-BigInt::from(zero)),
        };
        let (left,lf,lo)=coordinate(left);
        let (right,rf,ro)=coordinate(right);
        let mut out=Vec::new();
        for additional in signed_comparison_alternatives(left,lf,right,rf,&(ro-lo),relation) {
            if additional.is_empty() {
                out.push(self.clone());
                continue;
            }
            charge_call_work(work,self.relations.len().checked_add(additional.len())?)?;
            let mut relations=self.relations.as_ref().clone();
            relations.extend(additional);
            if let Some(proof)=DifferenceBounds::close(&self.axes,&relations,work)? {
                out.push(Self {axes:Rc::new(proof.hull()),relations:Rc::new(relations)});
            }
        }
        Some(out)
    }
}

pub(super) struct Plan {
    root:BlockOrdinal,
    blocks:Vec<Vec<Item>>,
    predicates:HashMap<OccurrenceOrdinal,Predicate>,
    largest:u64,
    zero:u64,
    arity:usize,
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
        let parameters=&body.boundary.parameters;
        let identities=body.boundary.checker_parameter_bindings.as_deref()?;
        let ty=&parameters.first()?.ty;
        if parameters.len()!=identities.len() || parameters.iter().any(|formal|&formal.ty!=ty) {return None;}
        let inputs=identities.iter().enumerate().map(|(axis,id)|(id,axis)).collect::<HashMap<_,_>>();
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
                    if let Some(&axis)=inputs.get(id) {break Operand::Axis(axis,false);}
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
            use std::cmp::Ordering;
            if let Some(&known)=st.observed_bool_literals.get(&at) {return Some(Predicate::Literal(known));}
            let (left,operator,right)=if *ty==ScalarType::F32 {
                st.projected_f32_comparisons.get(&at)?
            } else {st.observed_f64_binary.get(&at)?};
            let relation=IntegerRelation::from_operator(operator)?;
            Some(match (operand(*left)?,operand(*right)?) {
                (Axis(a,an),Axis(b,bn)) if a==b && an==bn => Predicate::Literal(relation.accepts(Ordering::Equal)),
                (Fixed(a),Fixed(b)) => Predicate::Literal(relation.accepts(a.cmp(&b))),
                (left,right)=>Predicate::Compare(left,right,relation),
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
                    if directive.output.has_module_values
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
                    planned.push(Item::Directive {site:at,obligation,narrowing:directive.operation==CheckerOperation::Narrow});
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
        (collected==st.checker_directives.len()).then_some(Self {root:st.root,blocks,predicates,largest,zero:sign,arity:parameters.len()})
    }

    fn split(&self,root:OccurrenceOrdinal,cells:Vec<RankCell>,work:&mut usize)->Option<(Vec<RankCell>,Vec<RankCell>)> {
        enum Eval {
            Visit(OccurrenceOrdinal),
            Negate,
            Right { operand:OccurrenceOrdinal, and:bool },
            Merge { skipped:Vec<RankCell>, and:bool },
        }
        let mut stack=vec![Eval::Visit(root)];
        let (mut yes,mut no)=(cells,Vec::new());
        while let Some(step)=stack.pop() {
            match step {
                Eval::Visit(at)=>{
                    if yes.is_empty() {continue;}
                    let input=std::mem::take(&mut yes);
                    match *self.predicates.get(&at)? {
                        Predicate::Literal(accepted)=>{
                            if accepted {yes=input;} else {no=input;}
                        }
                        Predicate::Compare(left,right,relation)=>{
                            for cell in input {
                                yes.extend(cell.cut(left,right,relation,self.arity,self.zero,work)?);
                                no.extend(cell.cut(left,right,relation.complement(),self.arity,self.zero,work)?);
                            }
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
            cells:Vec<RankCell>,
        }
        let edge=BigInt::from(self.largest);
        let mut axes=vec![(-&edge,edge.clone());self.arity];
        axes.push((BigInt::default(),BigInt::default())); // Zero coordinate for typed literals.
        let cell=RankCell {axes:Rc::new(axes),relations:Rc::new(Vec::new())};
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
                    Item::Directive {site,ref obligation,narrowing}=>{
                        active=true;
                        // A failed require observes a path; only Narrow
                        // changes the active domain. A partial Narrow is
                        // silent, while an empty structural path is reported.
                        let (passing,rejecting)=match *obligation {
                            Obligation::Literal(true)=>(path.cells.clone(),Vec::new()),
                            Obligation::Literal(false)=>(Vec::new(),path.cells.clone()),
                            Obligation::Predicate(predicate)=>self.split(predicate,path.cells.clone(),&mut work)?,
                        };
                        let report=if narrowing {passing.is_empty()} else {!rejecting.is_empty()};
                        if report {
                            charge_call_work(&mut work,path.history.len().saturating_add(1))?;
                            if record(IntegerCheckFailure {directive:site,state:IntegerInputs::closed(),axes:Vec::new(),
                                equal_axes:Vec::new()},path.history.clone())? {
                                return Some(CallableHistoryCompletion::LimitReached);
                            }
                        }
                        if narrowing {
                            if passing.is_empty() {break;}
                            path.cells=passing;
                        }
                    }
                    Item::Branch {condition,predicate,yes,no}=>{
                        let (passing,rejecting)=self.split(predicate,std::mem::take(&mut path.cells),&mut work)?;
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
    fn finite_rank_partitions_are_disjoint_and_exact_over_three_axes() {
        let source=RankCell {axes:Rc::new(vec![((-2).into(),2.into()),((-2).into(),2.into()),
            ((-2).into(),2.into()),(0.into(),0.into())]),relations:Rc::new(Vec::new())};
        let order=IntegerRelation::from_operator(&BinaryOperator::Less).unwrap();
        let equal=IntegerRelation::from_operator(&BinaryOperator::Equal).unwrap();
        let mut work=0;
        let ranges=source.cut(Operand::Axis(0,false),Operand::Axis(1,true),order,3,3,&mut work).unwrap();
        let selected=ranges.iter().flat_map(|cell| cell.cut(Operand::Axis(1,false),Operand::Axis(2,false),
            equal,3,3,&mut work).unwrap()).collect::<Vec<_>>();
        for x in -2..=2 {
            for y in -2..=2 {
                for z in -2..=2 {
                    let point=[BigInt::from(x),BigInt::from(y),BigInt::from(z),BigInt::default()];
                    let values=point.iter().collect::<Vec<_>>();
                    let count=selected.iter().filter(|cell|cell.axes.iter().zip(&point)
                        .all(|((lo,hi),value)|lo<=value && value<=hi)
                        && cell.relations.iter().all(|relation|relation.holds(&values))).count();
                    assert_eq!(count,usize::from(x < -y && y==z));
                }
            }
        }
    }
}
