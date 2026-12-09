//! Typed, effect-free tail recursion with a lexicographic integer rank.
//! At each stage a positive counter decreases by one; an earlier
//! exhausted counter cannot become positive. Other arguments are either retained or changed by a typed
//! constant increment whose complete reached range is established.
use super::*;
use super::super::reference::{BlockOrdinal, OccurrenceEdge, OccurrenceNode, OccurrenceParent, PlainNameIdentity};

enum Base {
    Forward(usize),
    Constant(BigInt),
}

struct Stage {
    counter:usize,
    guard:ByteSpan,
    recursive_when:bool,
    backedge:ByteSpan,
    increments:Vec<(usize,BigInt)>,
    zero_required:bool,
}

pub(in crate::scalar) enum ProjectedOutput {
    Literal(BigInt), Formal(usize), Additive(Vec<(usize,BigInt)>),
}
pub(in crate::scalar) struct Plan {
    stages:Vec<Stage>,
    base:Base,
    output:ByteSpan,
}

impl Plan {
    pub(super) fn prove(calls:&ProjectCallSiteResults,body:&FunctionCallSites)->Option<Self> {
        let structure=&body.structure;
        if body.self_tail_candidates.is_empty() || !body.checker_pure_calling_frame() || body.contextual_formal().is_some()
            || !body.assignments.is_empty() || !body.callable_escapes.is_empty()
            || !structure.checker_directives.is_empty() || !structure.module_storage_uses.is_empty()
            || !body.arms.is_empty()
            || structure.blocks.iter().any(|block|block.unsafe_context)
            || body.conditionals.is_empty()
        {return None;}
        let ids=body.boundary.checker_parameter_bindings.as_deref()?;
        if ids.len()!=body.boundary.parameters.len() || ids.is_empty()
            || body.boundary.parameters.iter().any(|slot|!is_integer_type(&slot.ty))
        {return None;}
        let [output]=body.boundary.results.as_slice() else {return None;};
        if !is_integer_type(&output.ty) {return None;}
        let terminal=|where_:BlockOrdinal| {
            let [item]=structure.blocks.get(where_.0)?.items.as_slice() else {return None;};
            let BlockItemKind::FinalOutput(slot)=item.kind else {return None;};
            (slot.output==0 && structure.checked_types.expressions.get(&slot.expression)==Some(&output.ty))
                .then_some(slot)
        };
        let plain=|site,slot|matches!(body.prepared_plain_name(site),
            Some(PlainNameIdentity::Lexical(id)) if ids.get(slot)==Some(id));
        let mut stages:Vec<Stage>=Vec::new();
        let mut exhausted=std::collections::HashSet::new();
        let mut slot=terminal(structure.root)?;
        while let Some(ConditionalRegion::Value {condition,then_block,else_block,..})=
            body.conditionals.get(&slot.expression)
        {
            let CheckerPredicate::Integer(predicate)=structure.checker_branches.get(condition)? else {return None;};
            let counter=ids.iter().position(|id|id==&predicate.binding)?;
            let counter_type=&body.boundary.parameters.get(counter)?.ty;
            if &predicate.ty!=counter_type || predicate.bound!=BigInt::default()
                || exhausted.contains(&counter)
            {return None;}
            let zero_required=matches!(predicate.operator,BinaryOperator::Equal|BinaryOperator::NotEqual);
            let recursive_when=match predicate.operator {
                BinaryOperator::Greater | BinaryOperator::NotEqual=>true,
                BinaryOperator::Equal | BinaryOperator::LessEqual=>false,
                _=>return None,
            };
            let (recursive,residual)=if recursive_when {(terminal(*then_block)?,terminal(*else_block)?)}
                else {(terminal(*else_block)?,terminal(*then_block)?)};
            let call=recursive.expression;
            if !body.self_tail_candidates.contains(&call) || !body.call_occurrences.iter().any(|site|site.ordinal==call) {
                return None;
            }
            let &(module,item)=structure.checker_direct_targets.get(&call)?;
            if !calls.function_body(module,item,None).is_some_and(|selected|std::ptr::eq(selected,body)) {return None;}
            let signature=body.checked_call_signatures.get(&call)?;
            if !matches!(signature.outputs.outputs.as_slice(),[slot] if slot.ty==output.ty)
                || !signature.parameters.iter().eq(body.boundary.parameters.iter().map(|slot|&slot.ty))
            {return None;}
            let literal=|at:OccurrenceOrdinal|structure.prepared_range_literals.get(&at).or_else(||structure.checker_integer_literals.get(&at));
            let mut increments=Vec::new();
            for (position,formal) in body.boundary.parameters.iter().enumerate() {
                let OccurrenceNode::Expression(operand)=*structure.edges.get(&(
                    OccurrenceParent::Expression(call),OccurrenceEdge::CallArgument(position)))? else {return None;};
                if structure.checked_types.expressions.get(&operand)!=Some(&formal.ty) {return None;}
                if position!=counter {
                    if plain(operand,position) {continue;}
                    if let Some(earlier)=stages.iter_mut().find(|earlier|earlier.counter==position) {
                        if literal(operand).is_some_and(|value|value==&BigInt::default()) {
                            // A later zero literal is the same retained value
                            // only for an earlier rank known to end at zero.
                            earlier.zero_required=true;
                            continue;
                        }
                    }
                }
                let (left,op,right)=structure.prepared_range_binary.get(&operand)
                    .or_else(||structure.prepared_machine_integer_binary.get(&operand))?;
                if [left,right].into_iter().any(|site|structure.checked_types.expressions.get(site)!=Some(&formal.ty)) {
                    return None;
                }
                if position==counter {
                    if *op!=BinaryOperator::Subtract || !plain(*left,counter)
                        || !literal(*right).is_some_and(|value|value==&BigInt::from(1u8))
                    {return None;}
                } else {
                    // Constant arithmetic on an accumulator is safe only
                    // after we authenticate every step's same typed operand
                    // and separately verify the complete reached range.
                    let delta=match op {
                        BinaryOperator::Add if plain(*left,position)=>literal(*right)?.clone(),
                        BinaryOperator::Add if plain(*right,position)=>literal(*left)?.clone(),
                        BinaryOperator::Subtract if plain(*left,position)=>-literal(*right)?,
                        _=>return None,
                    };
                    increments.push((position,delta));
                }
            }
            exhausted.insert(counter);
            stages.push(Stage{counter,guard:body.occurrences.get(condition.0)?.span,
                recursive_when,backedge:body.occurrences.get(call.0)?.span,increments,zero_required});
            slot=residual;
        }
        if stages.is_empty() || stages.len()!=body.conditionals.len()
            || stages.len()!=body.call_occurrences.len()
            || stages.iter().any(|stage|stage.increments.iter().any(|(slot,_)|exhausted.contains(slot)))
            || structure.blocks.len()!=stages.len().checked_mul(2)?.checked_add(1)?
        {return None;}
        let base=slot;
        let outcome=if let Some(PlainNameIdentity::Lexical(id))=body.prepared_plain_name(base.expression) {
            let slot=ids.iter().position(|current| current==id)?;
            if body.boundary.parameters.get(slot)?.ty!=output.ty {return None;}
            Base::Forward(slot)
        } else {
            let constant=structure.prepared_range_literals.get(&base.expression)
                .or_else(||structure.checker_integer_literals.get(&base.expression))?.clone();
            if !super::super::typecheck::integer_literal_fits_type(&constant,&output.ty) {return None;}
            Base::Constant(constant)
        };
        Some(Self {stages,base:outcome,output:base.span})
    }

    pub(super) fn evaluate(&self,body:&FunctionCallSites,arguments:&[&BigInt])->Option<(Vec<BigInt>,BigInt)> {
        if arguments.len()!=body.boundary.parameters.len() || !body.boundary.parameters.iter().zip(arguments)
            .all(|(parameter,value)|super::super::typecheck::integer_literal_fits_type(value,&parameter.ty))
        {return None;}
        let zero=BigInt::default();
        let depths=self.stages.iter().map(|stage| {
            let value=*arguments.get(stage.counter)?;
            if stage.zero_required && value<&zero {return None;}
            Some(value.max(&zero).clone())
        }).collect::<Option<Vec<_>>>()?;
        let mut final_arguments=arguments.iter().map(|value|(*value).clone()).collect::<Vec<_>>();
        for (stage,depth) in self.stages.iter().zip(&depths) {
            for (slot,delta) in &stage.increments {
                let current=final_arguments.get_mut(*slot)?;
                let end=&*current+depth*delta;
                // A fixed increment is monotone. Since the entry and the
                // end fit the original type, every intervening ordinary
                // arithmetic result does too. Sign changes across stages
                // are checked against each stage's actual starting value.
                if !super::super::typecheck::integer_literal_fits_type(&end,&body.boundary.parameters.get(*slot)?.ty) {
                    return None;
                }
                *current=end;
            }
            if depth!=&zero { *final_arguments.get_mut(stage.counter)?=BigInt::default(); }
        }
        let output=match &self.base {
            Base::Constant(value)=>value.clone(),
            Base::Forward(slot)=>final_arguments.get(*slot)?.clone(),
        };
        Some((depths,output))
    }

    // Seal the complete typed arithmetic envelope before projecting a
    // returned formal. An exact final formula alone cannot certify that
    // every intermediate written value stays inside its original type.
    pub(in crate::scalar) fn projected_output(
        &self,body:&FunctionCallSites,domains:&[Rc<IntegerSet>],work:&mut usize,
    ) -> Option<Vec<(Vec<Rc<IntegerSet>>,ProjectedOutput)>> {
        if domains.len()!=body.boundary.parameters.len() {return None;}
        let zero=BigInt::default();
        let original=domains.iter().zip(&body.boundary.parameters).map(|(set,formal)| {
            super::super::checker_flow::charge_call_work(work,set.interval_count())?;
            let (min,max)=set.extremes()?;
            let (ty_min,ty_max)=super::super::typecheck::integer_bounds(&formal.ty)?;
            (min>=&ty_min && max<=&ty_max).then(||(min.clone(),max.clone()))
        }).collect::<Option<Vec<_>>>()?;
        let mut envelopes=original.clone();
        for stage in &self.stages {
            let (min,max)=original.get(stage.counter)?;
            if stage.zero_required && min<&zero {return None;}
            let (min,max)=(min.max(&zero),max.max(&zero));
            for (slot,delta) in &stage.increments {
                super::super::checker_flow::charge_call_work(work,1)?;
                let (left,right)=(min*delta,max*delta);
                let (lo,hi)=if left<=right {(left,right)} else {(right,left)};
                let prior=envelopes.get_mut(*slot)?;
                let end_lo=&prior.0+lo;
                let end_hi=&prior.1+hi;
                let (ty_min,ty_max)=super::super::typecheck::integer_bounds(&body.boundary.parameters.get(*slot)?.ty)?;
                if end_lo<ty_min || end_hi>ty_max {return None;}
                *prior=(end_lo,end_hi);
            }
        }
        let slot=match &self.base {
            Base::Constant(value) => return Some(vec![(domains.to_vec(),ProjectedOutput::Literal(value.clone()))]),
            Base::Forward(slot) => *slot,
        };
        let deltas=self.stages.iter().filter_map(|stage|stage.increments.iter()
            .find(|(changed,delta)|*changed==slot && delta.bits()!=0)
            .map(|(_,delta)|(stage.counter,delta))).collect::<Vec<_>>();
        if !deltas.is_empty() {
            // Each sign lane yields a linear result over the original
            // coordinates. The intermediate checked step envelope above
            // is still necessary; the formula is not runtime arithmetic.
            use super::super::symbolic_integer::IntegerIntersection;
            let mut working=vec![(domains.to_vec(),vec![(slot,BigInt::from(1u8))])];
            for (counter,delta) in deltas {
                let (low,high)=original.get(counter)?;
                let mut next=Vec::new();
                for (mut inputs,mut terms) in working {
                    super::super::checker_flow::charge_call_work(work,1)?;
                    if high<=&zero {next.push((inputs,terms));continue;}
                    if low>=&zero {terms.push((counter,delta.clone()));next.push((inputs,terms));continue;}
                    let IntegerIntersection::Changed(positive)=inputs[counter].intersection(
                        &IntegerSet::closed_interval(BigInt::from(1u8),high.clone())?) else {return None;};
                    let IntegerIntersection::Changed(nonpositive)=inputs[counter].intersection(
                        &IntegerSet::closed_interval(low.clone(),zero.clone())?) else {return None;};
                    let mut other=inputs.clone();
                    other[counter]=Rc::new(positive);
                    let mut other_terms=terms.clone();
                    other_terms.push((counter,delta.clone()));
                    inputs[counter]=Rc::new(nonpositive);
                    next.push((inputs,terms));
                    next.push((other,other_terms));
                }
                working=next;
            }
            return Some(working.into_iter().map(|(inputs,terms)|(inputs,ProjectedOutput::Additive(terms))).collect());
        }
        if !self.stages.iter().any(|stage|stage.counter==slot) {
            return Some(vec![(domains.to_vec(),ProjectedOutput::Formal(slot))]);
        }
        let (min,max)=original.get(slot)?;
        if max<=&zero {return Some(vec![(domains.to_vec(),ProjectedOutput::Formal(slot))]);}
        if min>=&zero {return Some(vec![(domains.to_vec(),ProjectedOutput::Literal(zero))]);}
        use super::super::symbolic_integer::IntegerIntersection;
        let IntegerIntersection::Changed(positive)=domains[slot].intersection(
            &IntegerSet::closed_interval(BigInt::from(1u8),max.clone())?) else {return None;};
        let IntegerIntersection::Changed(negative)=domains[slot].intersection(
            &IntegerSet::closed_interval(min.clone(),zero.clone())?) else {return None;};
        let mut positive_inputs=domains.to_vec();
        let mut negative_inputs=domains.to_vec();
        positive_inputs[slot]=Rc::new(positive);
        negative_inputs[slot]=Rc::new(negative);
        Some(vec![(negative_inputs,ProjectedOutput::Formal(slot)),(positive_inputs,ProjectedOutput::Literal(zero))])
    }

    pub(in crate::scalar) fn history_stages(&self) -> impl Iterator<Item=(usize,ByteSpan,ByteSpan,bool)> + '_ {
        self.stages.iter().map(|stage|(stage.counter,stage.guard,stage.backedge,stage.recursive_when))
    }

    pub(super) fn trace(&self,trace:&mut failure_search::StartUpSearch, source:&SourceIdentity, depths:Vec<BigInt>)->Option<()> {
        use failure_search::{IndependentRankedPrefix,PathStep};
        let at=|span|wosy_syntax::SourceSpan::new(source.clone(),span);
        if depths.len()!=self.stages.len() {return None;}
        let mut ingress=Vec::new();
        for (stage,depth) in self.stages.iter().zip(depths) {
            let condition=at(stage.guard);
            if depth!=BigInt::default() {
                let prefix=IndependentRankedPrefix::new(ingress.clone(),condition.clone(),
                    stage.recursive_when,at(stage.backedge));
                trace.append(PathStep::IndependentlyRankedPrefix{prefix:Rc::new(prefix),depth})?;
            }
            trace.branch(condition.clone(),!stage.recursive_when)?;
            ingress.push(PathStep::Branch {condition,accepted:!stage.recursive_when});
        }
        trace.append(PathStep::Output(at(self.output)))
    }
}
